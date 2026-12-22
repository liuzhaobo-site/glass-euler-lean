import Paper.Sections.WaveMotion

/-! §8.3. Ordered classes at a fixed time. Only adjacent signed gaps
are assumed, and all remaining conclusions allow touching closed envelopes. -/
noncomputable section
open Set MeasureTheory Real
namespace Glass

variable {H t w : ℝ} {L : ℕ} {H₀ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
  {i j : Fin L}

/-- The signed gap assumption applies only to the boundaries present at t. -/
def AdjacentGaps (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ) (w t : ℝ) : Prop :=
  ∀ i j : Fin L, j.val = i.val + 1 →
    groupWeight H₀ w (fun k => a.X k 0) t i j = 0 → a.X i t + 2*w^5 ≤ a.X j t

theorem AdjacentGaps.ordered (hd : AdjacentGaps a H₀ w t) (hc : IsCutProfile H₀)
    (hw : 0 < w) (hs : SharedSpeed a H₀ w) (ht : t ∈ Icc 0 H) :
    Monotone (fun i => a.X i t) := by
  have h (i j : Fin L) (hij : j.val = i.val + 1) : a.X i t ≤ a.X j t := by
    by_cases he : 0 < groupWeight H₀ w (fun k => a.X k 0) t i j
    · have hi : a.X i 0 ≤ a.X j 0 := hs.1 (by omega : i ≤ j)
      linarith only [hi,a.group_spacing hc hw ht he (hs.2.2 i j)]
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2*w^5)).trans
      (hd i j hij (group_cross_zero hc hw he).1)
  cases L with
  | zero => intro i; exact Fin.elim0 i
  | succ L => exact Fin.monotone_iff_le_succ.mpr fun i => h i.castSucc i.succ rfl

theorem AdjacentGaps.across (hd : AdjacentGaps a H₀ w t) (hc : IsCutProfile H₀)
    (hw : 0 < w) (hs : SharedSpeed a H₀ w) (ht : t ∈ Icc 0 H)
    (hij : i ≤ j) (hn : ¬0 < groupWeight H₀ w (fun k => a.X k 0) t i j) :
    a.X i t + 2*w^5 ≤ a.X j t := by
  have hm := hd.ordered hc hw hs ht
  by_contra! h
  apply hn
  rw [groupWeight_pos hc hw]
  intro u v huv hu hv
  have hi : i ≤ u := by omega
  have hj : v ≤ j := by omega
  have hp : 0 < groupWeight H₀ w (fun k => a.X k 0) t u v := by
    by_contra he
    exact h.not_ge ((add_le_add_left (hm hi) _).trans
      ((hd u v huv (group_cross_zero hc hw he).1).trans (hm hj)))
  exact (groupWeight_pos hc hw _ _ u v).mp hp u v huv (by omega) (by omega)

theorem wave_self_bounds (hc : IsCutProfile H₀) (hw : 0 < w)
    (a : TrialBand (Fin L) .a H) (t : ℝ) (i : Fin L) :
    waveLeft a H₀ w t i ≤ a.X i t - w^5 ∧ a.X i t + w^5 ≤ waveRight a H₀ w t i := by
  obtain ⟨l,r,hl,hr,h⟩ := wave_edges hc hw a t i
  have he := h ⟨i,(group_equivalence hc hw _ _).refl _⟩
  rw [hl,hr]
  exact ⟨sub_le_sub he.1 le_rfl,add_le_add he.2 le_rfl⟩

theorem wave_edges_eq (hc : IsCutProfile H₀) (hw : 0 < w)
    (hp : 0 < groupWeight H₀ w (fun k => a.X k 0) t i j) :
    waveLeft a H₀ w t i = waveLeft a H₀ w t j ∧
    waveRight a H₀ w t i = waveRight a H₀ w t j := by
  have he := group_equivalence hc hw (fun k => a.X k 0) t
  obtain ⟨l,r,hl,hr,h⟩ := wave_edges hc hw a t i
  obtain ⟨u,v,hu,hv,g⟩ := wave_edges hc hw a t j
  rw [hl,hr,hu,hv]
  exact ⟨congrArg (fun x => x-w^5) (le_antisymm (h ⟨u,he.trans hp u.property⟩).1
      (g ⟨l,he.trans (he.symm hp) l.property⟩).1),
    congrArg (fun x => x+w^5) (le_antisymm (g ⟨r,he.trans (he.symm hp) r.property⟩).2
      (h ⟨v,he.trans hp v.property⟩).2)⟩

theorem AdjacentGaps.edge_order (hd : AdjacentGaps a H₀ w t) (hc : IsCutProfile H₀)
    (hw : 0 < w) (hs : SharedSpeed a H₀ w) (ht : t ∈ Icc 0 H)
    (hij : i ≤ j) (hn : ¬0 < groupWeight H₀ w (fun k => a.X k 0) t i j) :
    waveRight a H₀ w t i ≤ waveLeft a H₀ w t j := by
  have he := group_equivalence hc hw (fun k => a.X k 0) t
  obtain ⟨_,r,_,hr,_⟩ := wave_edges hc hw a t i
  obtain ⟨l,_,hl,_,_⟩ := wave_edges hc hw a t j
  have hri : r.val ≤ j := le_of_not_gt fun h =>
    hn (group_interval hc hw r.property hij h.le).1
  have hrl : r.val ≤ l.val := le_of_not_gt fun h =>
    hn (he.trans r.property (group_interval hc hw (he.symm l.property) h.le hri).2)
  have hn' : ¬0 < groupWeight H₀ w (fun k => a.X k 0) t r l :=
    fun h => hn (he.trans (he.trans r.property h) (he.symm l.property))
  rw [hr,hl]
  linarith only [hd.across hc hw hs ht hrl hn']

theorem AdjacentGaps.edges (hd : AdjacentGaps a H₀ w t) (hc : IsCutProfile H₀)
    (hw : 0 < w) (hs : SharedSpeed a H₀ w) (ht : t ∈ Icc 0 H)
    (hij : j.val = i.val + 1)
    (hz : groupWeight H₀ w (fun k => a.X k 0) t i j = 0) :
    waveRight a H₀ w t i = a.X i t + w^5 ∧ waveLeft a H₀ w t j = a.X j t - w^5 := by
  have hm := hd.ordered hc hw hs ht
  have he := group_equivalence hc hw (fun k => a.X k 0) t
  have hn := not_lt.mpr hz.le
  obtain ⟨_,r,_,hr,_⟩ := wave_edges hc hw a t i
  obtain ⟨l,_,hl,_,_⟩ := wave_edges hc hw a t j
  have hri : r.val ≤ i := le_of_not_gt fun h =>
    hn (group_interval hc hw r.property (by omega : i ≤ j) (by omega)).1
  have hjl : j ≤ l.val := le_of_not_gt fun h =>
    hn (group_interval hc hw (he.symm l.property) (by omega : l.val ≤ i) (by omega)).2
  refine ⟨le_antisymm ?_ (wave_self_bounds hc hw a t i).2,
    le_antisymm (wave_self_bounds hc hw a t j).1 ?_⟩
  · rw [hr]
    exact add_le_add (hm hri) le_rfl
  rw [hl]
  exact sub_le_sub (hm hjl) le_rfl

end Glass
