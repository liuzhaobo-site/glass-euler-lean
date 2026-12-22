import Paper.Sections.CutAverage
import Paper.Sections.ClassDensity
import Paper.Sections.TrialGroups

/-! The actual correction (7.6) and the density defining (9.2).
The time derivative in the generator holds masses fixed. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {N : ℕ} {H₀ φ : ℝ → ℝ} {t w M C y : ℝ}

def bandCost (a : TrialBand (Fin N) .a H) (H₀ φ : ℝ → ℝ) (w y t : ℝ) :=
  cellCostDensity (fun _ : Unit => fun s i => a.m i s) (fun _ => fun s i => a.X i s)
    (fun _ => groupWeight H₀ w (fun i => a.X i 0)) φ y w () t

def groupCorrection (γ : ℝ) (a : TrialBand (Fin N) .a H) (U : Path) (H₀ : ℝ → ℝ)
    (w t : ℝ) (l : Fin N) :=
  let Y := fun i => a.X i 0
  let p := groupWeight H₀ w Y
  let m := fun i => a.m i t
  cutAverage (fun i : groupClass H₀ w Y t l => m i.val)
    (fun i x => a.labelDensity t x i.val) (fun x => stateMatrix γ (U t x))
    (fun i => deriv (fun s => shockField γ (-1) (blendMass (p s) m i.val)) t)

set_option maxHeartbeats 750000 in
theorem group_correction_bound {a : TrialBand (Fin N) .a H} {U : Path} {l : Fin N}
    (ht : t ∈ Icc 0 H) (hφ : IsLeafKernel φ) (hw : 0 < w) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hz : ∀ x, ‖stateMatrix γ (U t x)‖ ≤ M)
    (hi : ∀ x, ‖(stateMatrix γ (U t x))⁻¹‖ ≤ M)
    (hb : GroupBounds γ C H₀ w (fun i => a.X i 0) (fun i => a.m i t) t l)
    (hx : ∀ i : groupClass H₀ w (fun i => a.X i 0) t l, |a.X i.val t - y| ≤ 5*w/8) :
    ‖groupCorrection γ a U H₀ w t l‖ ≤ M^2 * (2*C) * bandCost a H₀ φ w y t := by
  let Y := fun i => a.X i 0
  let m := fun i => a.m i t
  let I := groupClass H₀ w Y t l
  have hpair : (∑ i : I, ∑ j : I, if i < j then m i.val*m j.val *
      |deriv (fun s => groupWeight H₀ w Y s i.val j.val) t| else 0) ≤
      2 * bandCost a H₀ φ w y t :=
    group_cut_density (m := m) (Y := Y) (y := y) (X := fun i => a.X i t) (t := t) (a := l) hφ hw
      (fun i => a.pos i t ht) hx
  have hn : 0 ≤ 2 * bandCost a H₀ φ w y t := by
    refine le_trans ?_ hpair
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split
    · exact mul_nonneg (mul_nonneg (a.pos _ t ht) (a.pos _ t ht)) (abs_nonneg _)
    · exact le_rfl
  have hmass : 0 ≤ ∑ i : I, m i.val := Finset.sum_nonneg fun _ _ => a.pos _ t ht
  rw [show M^2 * (2*C) * bandCost a H₀ φ w y t = M^2 * (C * (2 * bandCost a H₀ φ w y t)) by ring]
  unfold groupCorrection
  refine cut_average_bound (ι := I) (m := fun i => m i.val) (q := fun i x => a.labelDensity t x i.val) (fun i => (a.label_spec ht i.val).2.1)
    (fun i => (a.label_spec ht i.val).2.2) (fun i => a.label_mass i.val) hM hz hi
    (mul_nonneg hC hn) ?_
  have h₁ := hb.1
  rw [group_class_mass] at h₁
  exact h₁.trans ((mul_le_mul_of_nonneg_left hpair (mul_nonneg hC hmass)).trans_eq (by ring))

end Glass
