import Paper.Sections.SweptCover
import Paper.Sections.FirstPass
import Paper.Sections.Seeded

/-! §§7–9. A cell and a time step specify one compensator, including the
last possibly shortened step. Counting these slots gives the finer
O_H(ω² V²) cost of restoring the transverse factor in (8.1). -/
noncomputable section
open Set Filter MeasureTheory Function
open scoped Classical
namespace Glass

variable {L n N : ℕ} {H V ω B : ℝ} {κ ν : Type}

theorem swept_count (a : TrialBand (Fin L) .a H)
    [Fintype κ] [Fintype ν] (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (hH : 0 ≤ H) (hL : L*ω^2 ≤ B)
    (ha : a.total H ≤ 2*V) (hd : d.total H ≤ 2*V) (hk : k.total H ≤ 2*V) :
    let E := fun t => 4*a.total t*(sweptCost a d ω t + sweptCost a k ω t)
    IntegrableOn E (Ioo 0 H) ∧
      (∫ t in Ioo 0 H, E t) ≤ 256*B*ω^2*V^2 := by
  intro E
  have hV : 0 ≤ V := by linarith only [ha,a.nonneg_total (right_mem_Icc.mpr hH)]
  obtain ⟨hi,h₁⟩ := swept_tube_count a d (fun h => nomatch h) hH hd ω
  obtain ⟨hj,h₂⟩ := swept_tube_count a k (fun h => nomatch h) hH hk ω
  let U := fun t => sweptCost a d ω t + sweptCost a k ω t
  have hu : IntegrableOn U (Ioo 0 H) := hi.add hj
  have hm := (a.continuous_total.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hdom : ∀ᵐ t ∂volume.restrict (Ioo 0 H), 0 ≤ E t ∧ E t ≤ 4*(2*V)*U t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
    have hn : 0 ≤ U t := add_nonneg (sweptCost_nonneg a d ω ht') (sweptCost_nonneg a k ω ht')
    exact ⟨mul_nonneg (mul_nonneg (by norm_num) (a.nonneg_total ht')) hn,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((a.before_total ht').trans ha) (by norm_num)) hn⟩
  have he : IntegrableOn E (Ioo 0 H) :=
    (hu.const_mul (4*(2*V))).mono'
      ((hm.aestronglyMeasurable.const_mul 4).mul hu.aestronglyMeasurable)
      (hdom.mono fun _ h => (Real.norm_of_nonneg h.1).trans_le h.2)
  refine ⟨he,(integral_mono_ae he (hu.const_mul (4*(2*V))) (hdom.mono fun _ h => h.2)).trans ?_⟩
  unfold U
  rw [integral_const_mul, integral_add hi hj]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ 4*(2*V))).trans ?_
  calc
    _ = 256*(L*ω^2)*ω^2*V^2 := by ring
    _ ≤ _ := by gcongr

/-- Time stamps are jω strictly below H. A step beginning at H contributes
no label, even when H is an exact multiple of the step length. -/
theorem swept_step_iff (hw : 0 < ω) (j : ℕ) :
    j < ⌈H/ω⌉₊ ↔ (j:ℝ)*ω ∈ Ico (0:ℝ) H := by
  rw [Nat.lt_ceil,lt_div_iff₀ hw]
  exact ⟨fun h => ⟨by positivity,h⟩,fun h => h.2⟩

/-- Count all labels including the leaves with zero mass. The compensator
bijection is separate from Seeded, which specifies only the target slots. -/
theorem TrialRun.Seeded.swept_card {F : MeshRun (Fin L) κ ν N n H}
    {J : Finset (Fin L)} {tag : CellTag (Fin L) N n}
    {z : Slot J (n+1) (Fin (10*N))} (hs : F.Seeded J z tag)
    (e : ↥J ≃ Fin (10*N) × Fin ⌈H/meshWidth 0 N⌉₊) :
    L = (n+1)*(10*N) + (10*N)*⌈H/meshWidth 0 N⌉₊ := by
  have he : J.card = (10*N)*⌈H/meshWidth 0 N⌉₊ := by
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr e
  have hc : Jᶜ = Finset.univ.image (uncurry tag) := by
    ext l
    simp only [Finset.mem_compl,hs.covers,Finset.mem_image,Finset.mem_univ,true_and,
      Prod.exists,uncurry_apply_pair]
  have hcount := Finset.card_compl_add_card J
  rw [hc,Finset.card_image_of_injective _ hs.distinct,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,he] at hcount
  exact hcount.symm

theorem swept_card_bound (hH : 0 ≤ H) (hN : n+1 ≤ N)
    (hL : L ≤ (n+1)*(10*N) + (10*N)*⌈H/meshWidth 0 N⌉₊) :
    L*(meshWidth 0 N)^2 ≤ (5/4)*(H+2) := by
  let w := meshWidth 0 N
  have h₀ : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hw : 0 < w := mesh_width_pos _ (by omega)
  have hn : (n:ℝ)+1 ≤ N := by exact_mod_cast hN
  have hw' : (N:ℝ)*w = 1/8 := by
    unfold w meshWidth
    push_cast
    field_simp
    ring
  have hw₁ : w ≤ 1 := by
    have h : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    linarith only [hw',mul_le_mul_of_nonneg_right h hw.le]
  have ht : (⌈H/w⌉₊:ℝ)*w ≤ H+1 := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hH hw.le)).le hw.le
    rw [add_mul,div_mul_cancel₀ _ hw.ne',one_mul] at h
    exact h.trans (by linarith only [hw₁])
  have hu : ((n:ℝ)+1)*w ≤ 1 := (mul_le_mul_of_nonneg_right hn hw.le).trans
    (hw'.trans_le (by norm_num))
  have hl : (L:ℝ) ≤ ((n:ℝ)+1)*(10*N)+(10*N)*(⌈H/w⌉₊:ℝ) := by exact_mod_cast hL
  calc
    _ ≤ (((n:ℝ)+1)*(10*N)+(10*N)*(⌈H/w⌉₊:ℝ))*w^2 :=
      mul_le_mul_of_nonneg_right hl (sq_nonneg w)
    _ = 10*(N*w)*(((n:ℝ)+1)*w + (⌈H/w⌉₊:ℝ)*w) := by ring
    _ ≤ _ := by rw [hw']; linarith only [hu,ht]

theorem swept_run_count (hH : 0 ≤ H) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ} {F : MeshRun (Fin L) κ ν N n H}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {z : Slot J (n+1) (Fin (10*N))}
      {V : ℝ}, F.Seeded J z tag →
      (↥J ≃ Fin (10*N) × Fin ⌈H/meshWidth 0 N⌉₊) →
      F.a.total H ≤ 2*V → F.d.total H ≤ 2*V → F.k.total H ≤ 2*V →
      let w := meshWidth 0 N
      let E := fun t => 4*F.a.total t*(sweptCost F.a F.d w t + sweptCost F.a F.k w t)
      L*w^2 ≤ (5/4)*(H+2) ∧ IntegrableOn E (Ioo 0 H) ∧
        (∫ t in Ioo 0 H, E t) ≤ 256*((5/4)*(H+2))*w^2*V^2 := by
  filter_upwards [eventually_ge_atTop (n+1)] with N hN
  intro κ ν _ _ L F J tag z V hs e ha hd hk w E
  have hl := swept_card_bound hH hN (hs.swept_card e).le
  exact ⟨hl,swept_count F.a F.d F.k hH hl ha hd hk⟩

end Glass
