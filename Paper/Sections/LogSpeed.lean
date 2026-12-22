import Paper.Sections.StationarySlice
import Paper.Sections.EntropyR
import Paper.Sections.Inverse
import Paper.Sections.RowMatrix

/-! §8. The spatial rate of the logarithmic sound speed in conserved
coordinates, with no prior differentiability hypotheses on the profile. -/
noncomputable section
open Real MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

def soundRate (γ : ℝ) (M : GasMatrix) := (1-alpha γ)*columnQ γ M - beta γ*M 2 2

variable {γ : ℝ} {U : Profile} {Z F : ℝ → GasMatrix} {x : ℝ}

theorem stateMatrix_log_derivatives (hg : 1 < γ) (hz : ∀ y, Z y = stateMatrix γ (U y))
    (hd : HasDerivAt Z (Z x * F x) x) :
    HasDerivAt (fun y => log (pressure γ (U y))) (columnQ γ (F x)) x ∧
    HasDerivAt (fun y => entropy γ (U y)) (F x 2 2) x := by
  let q := fun y => log (pressure γ (U y))
  let S := fun y => entropy γ (U y)
  have he (y : ℝ) : Z y = gasMatrix γ (q y) (U y 1) (S y) := hz y
  have hw : HasDerivAt S (F x 2 2) x := by
    have ht : ∃ h t s, Z x = triGroup h t s := ⟨_,_,_,he x⟩
    have hp : 0 < Z x 2 2 := by rw [he]; exact exp_pos _
    simpa [he,gasMatrix,triGroup] using triangular_log_deriv ht hp hd
  have hentry (i j : Fin 3) : HasDerivAt
      (fun y => Z y i j) ((Z x * F x) i j) x :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
  have hzero : F x 1 0 = 0 := by
    have h : HasDerivAt (fun _ : ℝ => (0:ℝ)) (F x 1 0) x := by
      simpa [he,gasMatrix,triGroup,Matrix.mul_apply,Fin.sum_univ_succ] using hentry 1 0
    exact h.unique (hasDerivAt_const _ _)
  have hh : HasDerivAt (fun y => gasH γ (q y) (S y)) (gasH γ (q x) (S x)*F x 0 0) x := by
    simpa [he,gasMatrix,triGroup,Matrix.mul_apply,Fin.sum_univ_succ,hzero] using hentry 0 0
  have hl : HasDerivAt (fun y => alpha γ*q y + beta γ*S y) (F x 0 0) x := by
    unfold gasH at hh
    simpa only [log_exp,mul_div_cancel_left₀ _ (exp_pos _).ne'] using hh.log (exp_pos _).ne'
  refine ⟨?_,hw⟩
  change HasDerivAt q (columnQ γ (F x)) x
  simpa only [columnQ, Pi.sub_apply, add_sub_cancel_right,
    mul_div_cancel_left₀ _ (alpha_bounds hg).1.ne'] using
      (hl.sub (hw.const_mul (beta γ))).div_const (alpha γ)

theorem log_sound_deriv (hg : 1 < γ) (hz : ∀ y, Z y = stateMatrix γ (U y))
    (hd : HasDerivAt Z (Z x * F x) x) :
    HasDerivAt (fun y => log (acousticC γ (log (pressure γ (U y))) (entropy γ (U y))))
      (soundRate γ (F x)) x := by
  obtain ⟨hq,hs⟩ := stateMatrix_log_derivatives hg hz hd
  have he (q S : ℝ) : log (acousticC γ q S) =
      log (√γ) + ((1-alpha γ)*q - beta γ*S) := by
    rw [acousticC,cOut,zero_add,log_mul (Real.sqrt_pos.2 (zero_lt_one.trans hg)).ne'
      (exp_pos _).ne', log_exp,beta]
    ring
  simp_rw [he]
  exact ((hq.const_mul (1-alpha γ)).sub (hs.const_mul (beta γ))).const_add _

theorem soundRate_continuous (γ : ℝ) : Continuous (soundRate γ) := by
  have h₀ : Continuous (fun M : GasMatrix => M 0 0) := continuous_id.matrix_elem 0 0
  have h₂ : Continuous (fun M : GasMatrix => M 2 2) := continuous_id.matrix_elem 2 2
  exact (continuous_const.mul ((h₀.sub (continuous_const.mul h₂)).div_const _)).sub
    (continuous_const.mul h₂)

theorem soundRate_mix {ι : Type*} [Fintype ι] (γ : ℝ) (q : ι → ℝ) (R : ι → GasMatrix) :
    soundRate γ (mixR q R) = ∑ i, q i * soundRate γ (R i) := by
  simp only [soundRate,columnQ,mixR,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    div_eq_mul_inv,Finset.mul_sum, ← Finset.sum_sub_distrib,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem log_sound_integral (hg : 1 < γ) (hz : ∀ y, Z y = stateMatrix γ (U y))
    (hd : ∀ y, HasDerivAt Z (Z y * F y) y) (hc : Continuous F) (x y : ℝ) :
    log (acousticC γ (log (pressure γ (U y))) (entropy γ (U y))) -
      log (acousticC γ (log (pressure γ (U x))) (entropy γ (U x))) =
      ∫ z in x..y, soundRate γ (F z) :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => log_sound_deriv hg hz (hd z))
    (((soundRate_continuous γ).comp hc).intervalIntegrable x y)).symm

theorem log_sound_mix {ι : Type*} [Fintype ι] (hg : 1 < γ)
    (hz : ∀ y, Z y = stateMatrix γ (U y)) (q : ι → ℝ → ℝ) (R : ι → GasMatrix)
    (hd : ∀ y, HasDerivAt Z (Z y * mixR (fun i => q i y) R) y)
    (hc : ∀ i, Continuous (q i)) (x y : ℝ) :
    log (acousticC γ (log (pressure γ (U y))) (entropy γ (U y))) -
      log (acousticC γ (log (pressure γ (U x))) (entropy γ (U x))) =
      ∫ z in x..y, ∑ i, q i z * soundRate γ (R i) := by
  have hf : Continuous (fun z => mixR (fun i => q i z) R) :=
    continuous_finsetSum _ fun i _ => (hc i).smul continuous_const
  rw [log_sound_integral hg hz hd hf]
  simp_rw [soundRate_mix]

end Glass
