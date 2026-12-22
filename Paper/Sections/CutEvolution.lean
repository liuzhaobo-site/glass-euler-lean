import Paper.Sections.MovingPieces
import Paper.Sections.CutStability

/-! §8.4. Inside a launch step the finite switching set is determined
by the initial gaps alone. The right hand sides for each fixed partition
are allowed to disagree at the cut. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology NNReal Classical
namespace Glass
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]
  {a b H w : ℝ} {L : ℕ} {H₀ : ℝ → ℝ} {K : ℝ≥0}
  {Z : P → Fin L → ℝ}

abbrev CutPattern (L : ℕ) := Fin L → Fin L → Prop

def pattern (H₀ : ℝ → ℝ) (w : ℝ) (Y : Fin L → ℝ) (t : ℝ) : CutPattern L :=
  fun i j => 0 < groupWeight H₀ w Y t i j

def switchedField (H₀ : ℝ → ℝ) (w : ℝ) (Z : P → Fin L → ℝ)
    (F : CutPattern L → P → ℝ → E → E) (p : P) (s : ℝ) :=
  F (pattern H₀ w (Z p) s) p s

variable {F : CutPattern L → P → ℝ → E → E}

theorem switched_pieces (hc : IsCutProfile H₀) (hw : 0 < w)
    (ha : 0 ≤ a) (hb : b ≤ H)
    (hl : ∀ C p s, s ∈ Icc a b → LipschitzWith K (F C p s))
    (hf : ∀ C x, ContinuousOn (fun z : P × ℝ => F C z.1 z.2 x) (univ ×ˢ Icc a b))
    (p : P) :
    TrialPieces (finite_cutEvents H w (orderedGap (Z p))).toFinset K a b
      (switchedField H₀ w Z F p) := by
  intro s hs t ht hst hd
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hdis : Disjoint (Ioo s t) (cutEvents H w (orderedGap (Z p))) :=
    Set.disjoint_left.mpr fun r h₁ h₂ => hd r (by simpa using h₂) h₁
  obtain ⟨u,hsu,hut⟩ := exists_between hst
  let C := pattern H₀ w (Z p) u
  refine ⟨F C p,?_,fun r hr => hl C p r (hsub hr),?_⟩
  · intro r hr
    have he : C = pattern H₀ w (Z p) r := funext fun i => funext fun j =>
      propext (cutArray_piece hc hw (ha.trans hs.1) (ht.2.trans hb) hdis ⟨hsu,hut⟩ hr i j)
    exact congrArg (fun k => F k p r) he
  intro x
  exact (hf C x).comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ h => ⟨mem_univ _,hsub h⟩)

theorem switched_moving [CompactSpace P] (hc : IsCutProfile H₀) (hw : 0 < w)
    (ha : 0 ≤ a) (hb : b ≤ H) (hz : Continuous Z)
    (hl : ∀ C p s, s ∈ Icc a b → LipschitzWith K (F C p s))
    (hf : ∀ C x, ContinuousOn (fun z : P × ℝ => F C z.1 z.2 x) (univ ×ˢ Icc a b)) :
    MovingPieces (fun p => (finite_cutEvents H w (orderedGap (Z p))).toFinset)
      K a b (switchedField H₀ w Z F) := by
  refine ⟨switched_pieces (Z := Z) hc hw ha hb hl hf,?_,?_⟩
  · have hk : IsCompact ((univ : Set P) ×ˢ Icc a b) := isCompact_univ.prod isCompact_Icc
    choose M hm using fun C => hk.exists_bound_of_continuousOn (hf C 0)
    obtain ⟨B,hB⟩ := (finite_range M).bddAbove
    refine ⟨B,fun p => ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hm (pattern H₀ w (Z p) s) (p,s) ⟨mem_univ _,hs⟩).trans (hB (mem_range_self _))
  intro p q hq
  have hst := groupWeight_stable_ae hc hw H ((hz.tendsto p).comp hq)
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) hst] with s hs hlim
  intro x
  have hcont := (hf (pattern H₀ w (Z p) s) x).comp_continuous
    (show Continuous (fun p : P => (p,s)) from continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _,hs⟩)
  apply ((hcont.tendsto p).comp hq).congr'
  filter_upwards [hlim] with n hn
  have he : pattern H₀ w (Z (q n)) s = pattern H₀ w (Z p) s :=
    funext fun i => funext fun j => propext (hn i j)
  exact congrArg (fun k => F k (q n) s x) he.symm

theorem switched_flow [CompleteSpace E] [CompactSpace P] [FirstCountableTopology P]
    (hc : IsCutProfile H₀) (hw : 0 < w) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H)
    (hz : Continuous Z) (hl : ∀ C p s, s ∈ Icc a b → LipschitzWith K (F C p s))
    (hf : ∀ C x, ContinuousOn (fun z : P × ℝ => F C z.1 z.2 x) (univ ×ˢ Icc a b))
    {x : P → E} (hx : Continuous x) :
    ∃ u : P → ℝ → E, (∀ p, u p a = x p) ∧
      (∀ p, AbsolutelyContinuousOnInterval (u p) a b) ∧
      (∀ p, ∀ᵐ s ∂volume.restrict (Icc a b),
        HasDerivAt (u p) (F (pattern H₀ w (Z p) s) p s (u p s)) s) ∧
      ContinuousOn (Function.uncurry u) (univ ×ˢ Icc a b) ∧
      ∀ p (v : ℝ → E), v a = x p → AbsolutelyContinuousOnInterval v a b →
        (∀ᵐ s ∂volume.restrict (Icc a b),
          HasDerivAt v (F (pattern H₀ w (Z p) s) p s (v s)) s) →
        EqOn v (u p) (Icc a b) :=
  moving_flow hab (switched_moving hc hw ha hb hz hl hf) hx

end Glass
