import Next.SliceVelocity
import Next.SliceChange
import Next.LeftRegular
import Next.RightRegular

/-! §§7.2, 8.4. State variation of the speed-weighted generator on the
whole line, uniformly over the frozen launch step and cut pattern. -/
noncomputable section
open Set Metric MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ w r δ C K D : ℝ} {φ H₀ : ℝ → ℝ}

theorem SpeedRange.velocity_lip (h : SpeedRange γ r δ C K D)
    (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
      (a : ℝ) (P : CutPattern L) (t : ℝ) (v v' : SliceState L κ ν),
      positiveTotal v.2.1 ≤ δ → positiveTotal v'.2.1 ≤ δ →
      v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r →
      v'.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r →
      ∀ i, |sliceVelocity γ H₀ φ w Z Y S τ a P t v i -
        sliceVelocity γ H₀ φ w Z Y S τ a P t v' i| ≤ A * dist v v' := by
  obtain ⟨A,hA,ha⟩ := h.left_lip L κ ν hg hc hφ hw
  obtain ⟨E,hE,he⟩ := h.right_lip L κ ν hg hc hφ hw
  refine ⟨max A E,by positivity,?_⟩
  intro Z Y S τ a P t v v' hv hv' hm hm' i
  rcases i with (l|j)|k
  · exact (ha Z Y S P t v v' hv hv' hm hm' l).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · exact (he Z Y S τ a t v v' hv hv' hm hm' j).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · change |(0:ℝ)-0| ≤ _
    rw [sub_self,abs_zero]
    positivity

private theorem weighted_sub_le {c d J V F b : ℝ} {R S : GasMatrix}
    (hc : |c| ≤ 3/2) (hv : |c-d| ≤ V * b)
    (hs : ‖S‖ ≤ J) (hf : ‖R-S‖ ≤ F*b) :
    ‖c • R - d • S‖ ≤ (3/2*F + V*J)*b := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c • S) _).trans ?_
  rw [← smul_sub,← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul hc hf (norm_nonneg _) (by norm_num))
    (mul_le_mul hv hs (norm_nonneg _) ((abs_nonneg _).trans hv))).trans_eq (by ring)

private theorem mixPhi_weighted {ι : Type} [Fintype ι] (q c : ι → ℝ) (R : ι → GasMatrix) :
    mixPhi q c R = mixR q (fun i => c i • R i) := by
  unfold mixPhi mixR
  apply Finset.sum_congr rfl
  intro i _
  change (c i * q i) • R i = q i • (c i • R i)
  rw [smul_smul,mul_comm]

theorem SpeedRange.phi_lip (h : SpeedRange γ r δ C K D)
    (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
      (a : ℝ) (P : CutPattern L) (t : ℝ) (v v' : SliceState L κ ν),
      positiveTotal v.2.1 ≤ δ → positiveTotal v'.2.1 ≤ δ →
      v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r →
      v'.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r →
      (∫ x, ‖slicePhi γ H₀ φ w Z Y S τ a P t v x -
        slicePhi γ H₀ φ w Z Y S τ a P t v' x‖) ≤ A * dist v v' := by
  obtain ⟨A,hA,ha⟩ := sliceQ_lip_all (L := L) (κ := κ) (ν := ν) hφ hw zero_le_one
  obtain ⟨J,hJ,hj⟩ := label_bounds hg
  obtain ⟨F,hF,hf⟩ := sliceField_lip L κ ν hg hc
  obtain ⟨V,hV,hu⟩ := h.velocity_lip L κ ν hg hc hφ hw
  refine ⟨Fintype.card (Labels (Fin L) κ ν) * (A*(3/2*J) + 1*(3/2*F + V*J)),
    by positivity,?_⟩
  intro Z Y S τ a P t v v' hv hv' hm hm'
  have hb := hv.trans h.small
  have hb' := hv'.trans h.small
  have hq := sliceQ_spec hφ hw Y v
  have hp := sliceQ_spec hφ hw Y v'
  let c := sliceVelocity γ H₀ φ w Z Y S τ a P t v
  let d := sliceVelocity γ H₀ φ w Z Y S τ a P t v'
  let R := sliceField γ H₀ w Z S t v
  let R' := sliceField γ H₀ w Z S t v'
  have hc' (i) : |c i| ≤ 3/2 := h.velocity_bound hg hc hφ hw Z Y S τ a P t v hv hm i
  simp only [slicePhi,mixPhi_weighted]
  refine mix_increment (q := sliceQ φ w Y v) (p := sliceQ φ w Y v')
    (R := fun i => c i • R i) (S := fun i => d i • R' i)
    (fun i => (hq i).2.2.1) (fun i => (hp i).2.2.1) (fun i => (hp i).2.1)
    ?_ (ha Y v v' hb hb') ?_ ?_
  · intro i
    rw [(hp i).2.2.2]
    exact le_trans (Finset.single_le_sum (f := fun j => max (v'.2.1 j) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ i)) hb'
  · intro i
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hc' i) (hj _ (sliceField_label (w := w) hc Z S t hb i)).1
      (norm_nonneg _) (by norm_num)
  · intro i
    exact weighted_sub_le (hc' i) (hu Z Y S τ a P t v v' hv hv' hm hm' i)
      (hj _ (sliceField_label (w := w) hc Z S t hb' i)).1 (hf w Z S t v v' i hb hb')

end Glass.LeafTable
