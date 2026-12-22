import Amplitude12
open Set MeasureTheory Real Metric Finset Filter
open scoped NNReal ContDiff
noncomputable section
namespace Glass.New12
variable {γ b b' : ℝ} {n : ℕ} {w w' z : Fin n → ℝ} {f g : Profile}

/-- The background discrepancy is measured on its actual translated support. -/
def backgroundCost (f g : Profile) (x : ℝ) : ℝ :=
    (Ioo (0:ℝ) 1).indicator (fun s => ‖f s-g s‖) (x-3)

theorem amplitude_bound {J : ℝ≥0} (hJ : LipschitzOnWith J (trainState γ) (Set.Icc (0:ℝ) 2))
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hbb : 0 ≤ b') (hbb' : b' ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i)
    (hs : ∑ i,w i ≤ b) (hs' : ∑ i,w' i ≤ b')
    (hi : Integrable (fun x => train γ b w z f (x-3)) (dx 6))
    (hj : Integrable (fun x => train γ b' w' z g (x-3)) (dx 6))
    (hk : Integrable (backgroundCost f g) (dx 6)) :
    l1 6 (fun x => train γ b w z f (x-3)) (fun x => train γ b' w' z g (x-3)) ≤
      6*((J:ℝ)*(|b-b'|+∑ i,|w i-w' i|)) + ∫ x, backgroundCost f g x ∂dx 6 := by
  let C : ℝ := (J:ℝ)*(|b-b'|+∑ i,|w i-w' i|)
  have : IsFiniteMeasure (dx 6) := by unfold dx; infer_instance
  have hc : Integrable (fun _ : ℝ => C) (dx 6) := integrable_const _
  unfold l1
  have h := integral_mono_ae (hi.sub hj).norm (hc.add hk)
    (Eventually.of_forall fun x => amplitude_pointwise hJ hb hb' hbb hbb' hw hw' hs hs' (x-3))
  simp only [Pi.add_apply,Pi.sub_apply] at h
  rw [integral_add hc hk] at h
  have hc' : (∫ _ : ℝ, C ∂dx 6) = 6*C := by
    rw [dx,setIntegral_const,Real.volume_real_Ioo_of_le (by norm_num),sub_zero,smul_eq_mul]
  rw [hc'] at h
  exact h
end Glass.New12
