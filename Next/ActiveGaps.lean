import Next.ActiveRegion

/-! §§7.2, 8.4. At a point of the closure of a grouping region,
the old class can include pairs whose weight has just become zero.
The gap inequalities below therefore keep equality on both sides. -/
open Set Real
namespace Glass

variable {P : Type*} [TopologicalSpace P] {L : ℕ}
  {H₀ : ℝ → ℝ} {w a b t B : ℝ} {Z : P → Fin L → ℝ} {C : CutPattern L}
  {p : P} {i j k : Fin L}

theorem active_time (h : (p,t) ∈ activeRegion H₀ w a b Z C) : t ∈ Icc a b :=
  closure_minimal (t := Prod.snd ⁻¹' Icc a b) (fun _ hz => hz.1)
    (isClosed_Icc.preimage continuous_snd) h

private theorem active_witness (h : (p,t) ∈ activeRegion H₀ w a b Z C) :
    ∃ q r, pattern H₀ w (Z q) r = C := by
  have hn : (activeRegion H₀ w a b Z C).Nonempty := ⟨(p,t),h⟩
  unfold activeRegion at hn
  obtain ⟨⟨q,r⟩,_,he⟩ := hn.of_closure
  exact ⟨q,r,he⟩

theorem active_equivalence (hc : IsCutProfile H₀) (hw : 0 < w)
    (h : (p,t) ∈ activeRegion H₀ w a b Z C) : Equivalence C := by
  obtain ⟨q,r,rfl⟩ := active_witness h
  exact group_equivalence hc hw (Z q) r

theorem active_interval_class (hc : IsCutProfile H₀) (hw : 0 < w)
    (h : (p,t) ∈ activeRegion H₀ w a b Z C) (hij : C i j)
    (hik : i ≤ k) (hkj : k ≤ j) : C i k ∧ C k j := by
  obtain ⟨q,r,rfl⟩ := active_witness h
  exact group_interval hc hw hij hik hkj

theorem active_gap_le (hc : IsCutProfile H₀) (hw : 0 < w) (hz : Continuous Z)
    (h : (p,t) ∈ activeRegion H₀ w a b Z C) (hne : i ≠ j) (hij : C i j) :
    orderedGap (Z p) i j ≤ w^4*(1-t*√w) := by
  refine le_on_closure (f := fun z : P × ℝ => orderedGap (Z z.1) i j)
    (g := fun z : P × ℝ => w^4*(1-z.2*√w)) ?_
    ((orderedGap_continuous i j).comp (hz.comp continuous_fst)).continuousOn
    (by fun_prop) h
  intro z hZ
  have hp : 0 < groupWeight H₀ w (Z z.1) z.2 i j := by
    change pattern H₀ w (Z z.1) z.2 i j
    rwa [hZ.2]
  rw [groupWeight,cutArray,ite_eq_right hne,cutWeight_pos hc hw] at hp
  exact hp.le

theorem active_gap_ge (hc : IsCutProfile H₀) (hw : 0 < w) (hz : Continuous Z)
    (h : (p,t) ∈ activeRegion H₀ w a b Z C) (hij : ¬ C i j) :
    w^4*(1-t*√w) ≤ orderedGap (Z p) i j := by
  have hne : i ≠ j := fun e => hij (e ▸ (active_equivalence hc hw h).refl i)
  refine le_on_closure (f := fun z : P × ℝ => w^4*(1-z.2*√w))
    (g := fun z : P × ℝ => orderedGap (Z z.1) i j) ?_ (by fun_prop)
    ((orderedGap_continuous i j).comp (hz.comp continuous_fst)).continuousOn h
  intro z hZ
  have hp : ¬ 0 < groupWeight H₀ w (Z z.1) z.2 i j := by
    change ¬ pattern H₀ w (Z z.1) z.2 i j
    rwa [hZ.2]
  rw [groupWeight,cutArray,ite_eq_right hne,cutWeight_pos hc hw] at hp
  exact le_of_not_gt hp

theorem active_cross_zero (hc : IsCutProfile H₀) (hw : 0 < w) (hz : Continuous Z)
    (h : (p,t) ∈ activeRegion H₀ w a b Z C) (hij : ¬ C i j) :
    groupWeight H₀ w (Z p) t i j = 0 ∧
    deriv (fun s => groupWeight H₀ w (Z p) s i j) t = 0 := by
  have hne : i ≠ j := fun e => hij (e ▸ (active_equivalence hc hw h).refl i)
  simp only [groupWeight,cutArray,ite_eq_right hne]
  exact cutWeight_separated hc hw (active_gap_ge hc hw hz h hij)

theorem active_earlier (hc : IsCutProfile H₀) (hw : 0 < w) (hz : Continuous Z)
    (h : (p,t) ∈ activeRegion H₀ w a b Z C) (hij : C i j) {s : ℝ} (hs : s < t) :
    0 < groupWeight H₀ w (Z p) s i j := by
  by_cases he : i = j
  · simp [groupWeight,cutArray,he]
  rw [groupWeight,cutArray,ite_eq_right he,cutWeight_pos hc hw]
  exact (active_gap_le hc hw hz h he hij).trans_lt (mul_lt_mul_of_pos_left
    (sub_lt_sub_left (mul_lt_mul_of_pos_right hs (sqrt_pos.mpr hw)) _) (pow_pos hw _))

theorem active_adjacent_le (hc : IsCutProfile H₀) (hw : 0 < w) (hz : Continuous Z)
    (h : (p,t) ∈ activeRegion H₀ w a b Z C) (hij : C i j)
    (l m : Fin L) (he : m.val = l.val+1) (hl : min i.val j.val ≤ l.val)
    (hm : l.val < max i.val j.val) :
    Z p m - Z p l ≤ w^4*(1-t*√w) := by
  refine le_on_closure (f := fun z : P × ℝ => Z z.1 m - Z z.1 l)
    (g := fun z : P × ℝ => w^4*(1-z.2*√w)) ?_ (by fun_prop) (by fun_prop) h
  intro z hZ
  have hp : pattern H₀ w (Z z.1) z.2 i j := by rwa [hZ.2]
  exact ((groupWeight_pos hc hw _ _ i j).mp hp l m he hl hm).le

theorem active_adjacent_ge (hc : IsCutProfile H₀) (hw : 0 < w) (hz : Continuous Z)
    (h : (p,t) ∈ activeRegion H₀ w a b Z C) (hij : ¬ C i j) :
    ∃ l m : Fin L, m.val = l.val+1 ∧ min i.val j.val ≤ l.val ∧
      l.val < max i.val j.val ∧ w^4*(1-t*√w) ≤ Z p m - Z p l := by
  by_contra! hn
  have hp := (groupWeight_pos hc hw (Z p) t i j).mpr hn
  exact hp.ne' (active_cross_zero hc hw hz h hij).1

theorem active_separation (hc : IsCutProfile H₀) (hw : 0 < w) (hz : Continuous Z)
    (h : (p,t) ∈ activeRegion H₀ w a b Z C) (hy : Monotone (Z p))
    (ha : 0 ≤ a) (hb : b * √w ≤ 1/2) (hord : i < j) (hij : ¬ C i j)
    {X : Fin L → ℝ} (he : X j - X i = Z p j - Z p i) : w^4/2 ≤ X j - X i := by
  have ht : t ∈ Icc 0 b := Icc_subset_Icc_left ha (active_time h)
  exact group_separation hc hw hy ht hb hord
    (not_lt.mpr (active_cross_zero hc hw hz h hij).1.le) he

theorem active_diameter (hc : IsCutProfile H₀) (hw : 0 < w) (hz : Continuous Z)
    (h : (p,t) ∈ activeRegion H₀ w a b Z C) (hy : ∀ q, Monotone (Z q))
    (ha : 0 ≤ a) (hB : L * w^2 ≤ B) (hij : C i j)
    {X : Fin L → ℝ} (he : X j - X i = Z p j - Z p i) : |X j - X i| ≤ B*w^2 := by
  rw [he]
  refine le_on_closure (f := fun z : P × ℝ => |Z z.1 j - Z z.1 i|)
    (g := fun _ => B*w^2) ?_ (by fun_prop) continuousOn_const h
  intro z hZ
  have hp : pattern H₀ w (Z z.1) z.2 i j := by rwa [hZ.2]
  exact group_diameter (X := Z z.1) hc hw (hy z.1) (ha.trans hZ.1.1) hB hp rfl

end Glass
