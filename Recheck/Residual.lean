import Paper.Sections.ProjectionCost
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Paper.Sections.LieDefs

noncomputable section
open Set MeasureTheory Glass
open scoped Matrix.Norms.Frobenius
namespace Recheck21
local instance frobTopology : TopologicalSpace GasMatrix :=
  (inferInstance : PseudoMetricSpace GasMatrix).toUniformSpace.toTopologicalSpace
set_option backward.isDefEq.respectTransparency false

-- TeX 705–711, 729–732. Integrate the actual clipped correction in
-- Frobenius norm. The estimate uses no uniform inverse mesh bound.
theorem projection_integral {ι κ : Type} [Fintype ι] [Fintype κ]
    {H ω V A M C D : ℝ} {N : ℕ} {W : κ → ℝ} {Q : ℝ → ℝ → ℝ}
    {I : κ → Set ℝ} {R : κ → ι → ℝ → ℝ → ℝ} {B : κ → ι → ℝ → ℝ → GasMatrix}
    {q : ι → ℝ → ℝ → ℝ}
    (hI : ∀ r, MeasurableSet (I r)) (hi : ∀ r, volume (I r) = ENNReal.ofReal ω)
    (hω : 0 < ω) (hC : 0 ≤ C) (hD : 0 ≤ D) (hv : 0 ≤ V)
    (hW : ∀ r, 0 ≤ W r) (hs : ∑ r, W r ≤ A*M^2)
    (hq : ∀ r, ∀ x ∈ I r, IntegrableOn (fun t => Q t x) (Ioo 0 H) ∧
      (∫ t in Ioo 0 H, Q t x) ≤ D*V)
    (hm : ∀ r, AEStronglyMeasurable (fun z : ℝ × ℝ => projectionTotal (R r) (B r) z.2 z.1)
      ((volume.restrict (I r)).prod (volume.restrict (Ioo 0 H))))
    (hb : ∀ r, ∀ x ∈ I r, ∀ t ∈ Ioo 0 H, (∑ i, q i t x) ≤ Q t x ∧
      ∀ i, 0 ≤ q i t x ∧ 0 ≤ R r i t x ∧
      (‖B r i t x‖ ≤ R r i t x ∨
       ‖B r i t x‖ ≤ C*((N:ℝ)⁻¹)^16 * q i t x * W r / ω)) :
    (∑ r, ∫ t in Ioo 0 H, ∫ x in I r, projectionTotal (R r) (B r) t x) ≤
      C*((N:ℝ)⁻¹)^16*D*A*V*M^2 := by
  have hh : 0 ≤ C*((N:ℝ)⁻¹)^16 := by positivity
  obtain ⟨he,hle⟩ := projection_cost hI hi hω hh hD hv hW hs hq hm
    (fun r x hx t ht => by
      obtain ⟨h,hh'⟩ := hb r x hx t ht
      exact projectionTotal_density (fun i => (hh' i).2.1) hω hh (hW r)
        (fun i => (hh' i).1) h (fun i => (hh' i).2.2))
  exact he ▸ hle

-- (5.30), no commutativity of products. The zero mean fixes the
-- additive constant in the spatial primitive. The mean is a unit.
theorem weighted_identity {Z E G : ℝ → GasMatrix} {A : GasMatrix}
    (hz : IntegrableOn Z (Ioo 0 1))
    (he : IntegrableOn (fun y => E y * Z y) (Ioo 0 1))
    (hzero : (∫ y in Ioo (0:ℝ) 1, E y * Z y) = 0)
    (ha : (∫ y in Ioo (0:ℝ) 1, Z y) = A) (hu : IsUnit A)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, E x - E y = G x - G y)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    E x = G x - (∫ y in Ioo (0:ℝ) 1, G y * Z y) * A⁻¹ := by
  let L := ContinuousLinearMap.mul ℝ GasMatrix (G x - E x)
  have hi : IntegrableOn (fun y => (G x - E x) * Z y) (Ioo 0 1) := L.integrable_comp hz
  have eq : (∫ y in Ioo (0:ℝ) 1, G y * Z y) = (G x - E x) * A := by
    calc
      _ = ∫ y in Ioo (0:ℝ) 1, (G x - E x)*Z y + E y*Z y := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        rw [← add_mul,show G x - E x + E y = G y by
          have hh := hd x hx y hy
          exact (show G x - E x + E y = G x - (E x - E y) by abel).trans (by rw [hh, sub_sub_cancel])]
      _ = _ := by
        rw [integral_add hi he,hzero,add_zero,← ha]
        exact L.integral_comp_comm hz
  rw [eq, Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det A).mp hu),
    sub_sub_cancel]

end Recheck21
