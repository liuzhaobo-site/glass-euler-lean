import Paper.Sections.CutEvolution

/-! §8.4. A field with a fixed grouping need only be controlled on
the closure of the region where that grouping occurs. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped NNReal Classical Topology
namespace Glass
variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : ℕ} {H₀ : ℝ → ℝ} {w H a b : ℝ} {Z : P → Fin L → ℝ} {K : ℝ≥0}

def activeRegion (H₀ : ℝ → ℝ) (w a b : ℝ) (Z : P → Fin L → ℝ)
    (C : CutPattern L) : Set (P × ℝ) :=
  closure {z | z.2 ∈ Icc a b ∧ pattern H₀ w (Z z.1) z.2 = C}

theorem activeRegion_compact [CompactSpace P] (H₀ : ℝ → ℝ) (w a b : ℝ)
    (Z : P → Fin L → ℝ) (C : CutPattern L) : IsCompact (activeRegion H₀ w a b Z C) := by
  have hk : IsCompact ((univ : Set P) ×ˢ Icc a b) := isCompact_univ.prod isCompact_Icc
  apply hk.of_isClosed_subset isClosed_closure
  exact closure_minimal (fun z hz => ⟨mem_univ _,hz.1⟩) (isClosed_univ.prod isClosed_Icc)

theorem active_interval (hc : IsCutProfile H₀) (hw : 0 < w)
    {s t : ℝ} (ha : 0 ≤ a) (hb : b ≤ H) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s < t) (p : P)
    (he : Disjoint (Ioo s t) (cutEvents H w (orderedGap (Z p)))) :
    ∃ C, (∀ r ∈ Ioo s t, pattern H₀ w (Z p) r = C) ∧
      ∀ r ∈ Icc s t, (p,r) ∈ activeRegion H₀ w a b Z C := by
  obtain ⟨u,hsu,hut⟩ := exists_between hst
  let C := pattern H₀ w (Z p) u
  have hC (r) (hr : r ∈ Ioo s t) : pattern H₀ w (Z p) r = C :=
    funext fun i => funext fun j => propext
      (cutArray_piece hc hw (ha.trans hs.1) (ht.2.trans hb) he hr ⟨hsu,hut⟩ i j)
  refine ⟨C,hC,?_⟩
  have hx : Continuous (fun r : ℝ => (p,r)) := continuous_const.prodMk continuous_id
  have hsub : Icc s t ⊆ (fun r : ℝ => (p,r)) ⁻¹' activeRegion H₀ w a b Z C := by
    rw [← closure_Ioo hst.ne]
    apply closure_minimal _ (isClosed_closure.preimage hx)
    exact fun r hr => subset_closure
      ⟨Icc_subset_Icc hs.1 ht.2 (Ioo_subset_Icc_self hr),hC r hr⟩
  exact fun _ hr => hsub hr

omit [NormedSpace ℝ E] in
theorem active_moving [CompactSpace P] (hc : IsCutProfile H₀) (hw : 0 < w)
    (ha : 0 ≤ a) (hb : b ≤ H) (hz : Continuous Z)
    {F : CutPattern L → P → ℝ → E → E}
    (hl : ∀ C p s, (p,s) ∈ activeRegion H₀ w a b Z C → LipschitzWith K (F C p s))
    (hf : ∀ C x, ContinuousOn (fun z : P × ℝ => F C z.1 z.2 x) (activeRegion H₀ w a b Z C)) :
    MovingPieces (fun p => (finite_cutEvents H w (orderedGap (Z p))).toFinset)
      K a b (switchedField H₀ w Z F) := by
  constructor
  · intro p s hs t ht hst hd
    have hdis : Disjoint (Ioo s t) (cutEvents H w (orderedGap (Z p))) :=
      Set.disjoint_left.mpr fun r h₁ h₂ => hd r (by simpa using h₂) h₁
    obtain ⟨C,he,hC⟩ := active_interval (Z := Z) hc hw ha hb hs ht hst p hdis
    refine ⟨F C p,?_,fun r hr => hl C p r (hC r hr),?_⟩
    · exact fun r hr => congrArg (fun k => F k p r) (he r hr).symm
    intro x
    exact (hf C x).comp (continuousOn_const.prodMk continuousOn_id) (fun r hr => hC r hr)
  · choose M hm using fun C =>
      (activeRegion_compact H₀ w a b Z C).exists_bound_of_continuousOn (hf C 0)
    obtain ⟨B,hB⟩ := (finite_range M).bddAbove
    refine ⟨B,fun p => ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hm (pattern H₀ w (Z p) s) (p,s) (subset_closure ⟨hs,rfl⟩)).trans
      (hB (mem_range_self _))
  · intro p q hq
    have hst := groupWeight_stable_ae hc hw H ((hz.tendsto p).comp hq)
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) hst] with s hs hlim
    intro x
    let C := pattern H₀ w (Z p) s
    have he : ∀ᶠ n in atTop, pattern H₀ w (Z (q n)) s = C :=
      hlim.mono fun n hn => funext fun i => funext fun j => propext (hn i j)
    have hh : Tendsto (fun n => (q n,s)) atTop (𝓝[activeRegion H₀ w a b Z C] (p,s)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hq.prodMk_nhds tendsto_const_nhds,
        he.mono fun n hn => subset_closure ⟨hs,hn⟩⟩
    apply (((hf C x) (p,s) (subset_closure ⟨hs,rfl⟩)).tendsto.comp hh).congr'
    exact he.mono fun n hn => congrArg (fun k => F k (q n) s x) hn.symm

end Glass
