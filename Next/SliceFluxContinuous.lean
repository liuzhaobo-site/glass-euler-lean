import Next.SliceVelocity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! §§7.2, 8.4. The velocity, mixed field and mean flux depend
continuously on the initial centres and time at a fixed state, with
the cut pattern and launch step held fixed. -/
noncomputable section
open Set Metric MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ w r δ C : ℝ} {φ H₀ : ℝ → ℝ} {p : Glass.State}
    {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

theorem SliceRange.velocity_continuous (h : SliceRange γ p r δ C)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ) (a : ℝ) (P : CutPattern L)
    (v : SliceState L κ ν) (hv : positiveTotal v.2.1 ≤ δ)
    (hm : v.2.2 ∈ closedBall (stateMatrix γ p) r) (i : Labels (Fin L) κ ν) :
    Continuous (fun q : (Fin L → ℝ) × ℝ => sliceVelocity γ H₀ φ w q.1 Y S τ a P q.2 v i) := by
  rcases i with (l|j)|k
  · exact h.left_continuous hg hc hφ hw Y S P v hv hm l
  · change Continuous (fun q : (Fin L → ℝ) × ℝ =>
      rightVelocity γ H₀ φ w q.1 Y S τ a q.2 v j)
    by_cases hj : j ∈ S
    · simp only [rightVelocity,ite_eq_left hj]
      exact h.sliceSpeed_continuous hg hc hφ hw Y S v hv hm (-1)
        continuous_const continuous_const continuous_const
    simp only [rightVelocity,ite_eq_right hj]
    by_cases ht : a < τ j
    · simp only [ite_eq_left ht]
      exact continuous_const
    simp only [ite_eq_right ht]
    exact h.sliceSpeed_continuous hg hc hφ hw Y S v hv hm (-1)
      continuous_const continuous_const continuous_const
  · exact continuous_const

private theorem continuous_mixPhi {X ι : Type} [TopologicalSpace X] [Fintype ι]
    (q c : X → ι → ℝ) (R : X → ι → GasMatrix) (hq : ∀ i, Continuous fun x => q x i)
    (hc : ∀ i, Continuous fun x => c x i) (hr : ∀ i, Continuous fun x => R x i) :
    Continuous (fun x => mixPhi (q x) (c x) (R x)) :=
  continuous_finsetSum _ (fun i _ => ((hc i).mul (hq i)).smul (hr i))

private theorem continuous_frozen_field {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (R : A → ℝ → B → GasMatrix) (v : B)
    (hR : Continuous (fun z : A × ℝ × B => R z.1 z.2.1 z.2.2)) :
    Continuous (fun z : (A × ℝ) × ℝ => R z.1.1 z.1.2 v) :=
  hR.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_const))

theorem SliceRange.phi_continuous (h : SliceRange γ p r δ C)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ) (a : ℝ) (P : CutPattern L)
    (v : SliceState L κ ν) (hv : positiveTotal v.2.1 ≤ δ)
    (hm : v.2.2 ∈ closedBall (stateMatrix γ p) r) :
    Continuous (fun z : ((Fin L → ℝ) × ℝ) × ℝ =>
      slicePhi γ H₀ φ w z.1.1 Y S τ a P z.1.2 v z.2) := by
  exact continuous_mixPhi
    (X := ((Fin L → ℝ) × ℝ) × ℝ) (ι := Labels (Fin L) κ ν)
    (fun z i => sliceQ φ w Y v i z.2)
    (fun z => sliceVelocity γ H₀ φ w z.1.1 Y S τ a P z.1.2 v)
    (fun z => sliceField γ H₀ w z.1.1 S z.1.2 v)
    (fun i => (sliceQ_spec hφ hw Y v i).1.comp continuous_snd)
    (fun i => (h.velocity_continuous hg hc hφ hw Y S τ a P v hv hm i).comp continuous_fst)
    (fun i => continuous_frozen_field (fun Z t u => sliceField γ H₀ w Z S t u i) v
      (sliceField_continuous hg hc w S i))

theorem SliceRange.flux_continuous (h : SliceRange γ p r δ C)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ) (a : ℝ) (P : CutPattern L)
    (v : SliceState L κ ν) (hv : positiveTotal v.2.1 ≤ δ)
    (hm : v.2.2 ∈ closedBall (stateMatrix γ p) r) :
    Continuous (fun q : (Fin L → ℝ) × ℝ => sliceFlux γ H₀ φ w q.1 Y S τ a P q.2 v) := by
  let f := fun q : (Fin L → ℝ) × ℝ => fun x : ℝ =>
    stateMatrix γ (sliceProfile γ H₀ φ w q.1 Y S q.2 v x) *
      slicePhi γ H₀ φ w q.1 Y S τ a P q.2 v x
  have hj : Continuous (fun z : ((Fin L → ℝ) × ℝ) × ℝ => ((z.1.1,z.1.2,v),z.2)) :=
    (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_const)).prodMk continuous_snd
  have hz := (h.matrix_continuousOn hg hc hφ hw Y S le_rfl).comp_continuous
    hj (fun _ => ⟨⟨hv,hm⟩,mem_univ _⟩)
  have hf : Continuous (Function.uncurry f) :=
    hz.mul (h.phi_continuous hg hc hφ hw Y S τ a P v hv hm)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf 0 1).neg

end Glass.LeafTable
