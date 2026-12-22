import Next.SliceFluxContinuous

/-! §8.4. Continuity of a single load at fixed state and cut pattern. -/
noncomputable section
open Set Metric
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ r δ C K D w : ℝ} {H₀ φ : ℝ → ℝ}
    {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

def sliceLoad (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (S : Finset κ) (τ : κ → ℝ) (a : ℝ) (P : CutPattern L) (t : ℝ)
    (v : SliceState L κ ν) (x : ℝ) :=
  mixB (stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t v x) 0 0)
    (fun i => sliceQ φ w Y v i x) (sliceVelocity γ H₀ φ w Z Y S τ a P t v)
    (sliceField γ H₀ w Z S t v)


private theorem freeze_cont {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (R : A → ℝ → B → GasMatrix) (v : B)
    (hR : Continuous (fun z : A × ℝ × B => R z.1 z.2.1 z.2.2)) :
    Continuous (fun z : A × ℝ => R z.1 z.2 v) :=
  hR.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

theorem SliceRange.load_continuous {p : Glass.State} (h : SliceRange γ p r δ C)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ) (a : ℝ) (P : CutPattern L)
    (v : SliceState L κ ν) (hv : positiveTotal v.2.1 ≤ δ)
    (hm : v.2.2 ∈ closedBall (stateMatrix γ p) r) (x : ℝ) (i j : Labels (Fin L) κ ν) :
    Continuous (fun z : (Fin L → ℝ) × ℝ => sliceLoad γ H₀ φ w z.1 Y S τ a P z.2 v x i j) := by
  have hj : Continuous (fun z : (Fin L → ℝ) × ℝ => ((z.1,z.2,v),x)) :=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).prodMk continuous_const
  have hz := (h.matrix_continuousOn hg hc hφ hw Y S le_rfl).comp_continuous
    hj (fun _ => ⟨⟨hv,hm⟩,mem_univ _⟩)
  have hf (k : Labels (Fin L) κ ν) :
      Continuous (fun z : (Fin L → ℝ) × ℝ => sliceField γ H₀ w z.1 S z.2 v k) :=
    freeze_cont (fun Z t u => sliceField γ H₀ w Z S t u k) v (sliceField_continuous hg hc w S k)
  have hs := h.velocity_continuous hg hc hφ hw Y S τ a P v hv hm
  have h0 : Continuous (fun z : (Fin L → ℝ) × ℝ =>
      stateMatrix γ (sliceProfile γ H₀ φ w z.1 Y S z.2 v x) 0 0) := hz.matrix_elem 0 0
  exact (((h0.mul ((hs i).sub (hs j))).mul
    (continuous_const (y := sliceQ φ w Y v i x))).mul
      (continuous_const (y := sliceQ φ w Y v j x))).smul
        (((hf i).mul (hf j)).sub ((hf j).mul (hf i)))

end Glass.LeafTable
