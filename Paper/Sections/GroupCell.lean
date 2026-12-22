import Paper.Sections.GroupCut
import Paper.Sections.MeshStationary
import Paper.Sections.AllocatedMass

/-! §9.2. A positive label in a closed mesh cell places the entire
positive-weight class in the core of the bump used in (9.2). -/
open MeasureTheory Set
namespace Glass.TrialBand

variable {N k : ℕ} {H x t w : ℝ} {φ H₀ : ℝ → ℝ}
    (a : TrialBand (Fin N) .a H) {l j : Fin N} {u : Fin (10*k)}

theorem group_cell {I : Finset (Fin N)} (hx : x ∈ meshCell 0 k u.val)
    (hq : 0 < a.labelDensity t x l)
    (hφ : IsLeafKernel φ) (hl : a.φ l = leafShape φ (meshWidth 0 k ^ 5))
    (hw : meshWidth 0 k ∈ Ioc (0:ℝ) (1/16))
    (hd : ∀ j ∈ I, |a.X j t - a.X l t| ≤ meshWidth 0 k / 16) :
    ∀ j ∈ I, |a.X j t - meshCenter k u| ≤ 5 * meshWidth 0 k / 8 := by
  have hpos := hw.1
  have hs : |x - a.X l t| < meshWidth 0 k ^ 5 := by
    by_contra! hn
    rw [labelDensity,hl,leafShape_zero hφ (pow_pos hpos 5) hn,mul_zero] at hq
    exact lt_irrefl _ hq
  have hpow : meshWidth 0 k ^ 5 ≤ meshWidth 0 k / 16 := by
    have hp := pow_le_pow_of_le_one hpos.le (by linarith [hw.2] : meshWidth 0 k ≤ 1)
      (by decide : 2 ≤ 5)
    nlinarith only [hp,mul_le_mul_of_nonneg_left hw.2 hpos.le]
  have hc := abs_le.mp ((meshCenter_half k u).mp hx)
  intro j hj
  rw [abs_le]
  constructor <;> linarith only [hc,abs_lt.mp hs,hpow,abs_le.mp (hd j hj)]

/-- Positive weight at t implies positive weight throughout the prefix.
Equality of velocities there preserves the original signed separation. -/
theorem group_spacing (hc : IsCutProfile H₀) (hw : 0 < w) (ht : t ∈ Icc 0 H)
    (hp : 0 < groupWeight H₀ w (fun i => a.X i 0) t l j)
    (hv : ∀ᵐ s ∂volume.restrict (Icc 0 H),
      0 < groupWeight H₀ w (fun i => a.X i 0) s l j → deriv (a.X j) s = deriv (a.X l) s) :
    a.X j t - a.X l t = a.X j 0 - a.X l 0 := by
  have hs : uIcc 0 t ⊆ Icc 0 H := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hder (i : Fin N) := ((a.lip i).mono hs).absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have he : a.X j t - a.X j 0 = a.X l t - a.X l 0 := by
    rw [← hder j,← hder l,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    have hsub : Ioc 0 t ⊆ Icc 0 H := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset hsub hv] with s hst hs'
    exact hs' (group_earlier hc hw hst.2 hp)
  linarith only [he]

theorem group_distance (hc : IsCutProfile H₀) (hw : 0 < w) (ht : t ∈ Icc 0 H)
    (hY : Monotone (fun i => a.X i 0)) (hN : N * w^3 ≤ 1/16)
    (hp : 0 < groupWeight H₀ w (fun i => a.X i 0) t l j)
    (hv : ∀ᵐ s ∂volume.restrict (Icc 0 H),
      0 < groupWeight H₀ w (fun i => a.X i 0) s l j → deriv (a.X j) s = deriv (a.X l) s) :
    |a.X j t - a.X l t| ≤ w/16 := by
  refine (group_diameter (X := fun i => a.X i t) hc hw hY ht.1 le_rfl hp
    (a.group_spacing hc hw ht hp hv)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hN hw.le]

theorem group_cell_of_speed (hx : x ∈ meshCell 0 k u.val) (hq : 0 < a.labelDensity t x l)
    (hφ : IsLeafKernel φ) (hl : a.φ l = leafShape φ (meshWidth 0 k ^ 5))
    (hw : meshWidth 0 k ∈ Ioc (0:ℝ) (1/16))
    (hc : IsCutProfile H₀) (ht : t ∈ Icc 0 H)
    (hY : Monotone (fun i => a.X i 0)) (hN : N * meshWidth 0 k ^ 3 ≤ 1/16)
    (hv : ∀ j, ∀ᵐ s ∂volume.restrict (Icc 0 H),
      0 < groupWeight H₀ (meshWidth 0 k) (fun i => a.X i 0) s l j →
      deriv (a.X j) s = deriv (a.X l) s) :
    ∀ j : groupClass H₀ (meshWidth 0 k) (fun i => a.X i 0) t l,
      |a.X j.val t - meshCenter k u| ≤ 5 * meshWidth 0 k / 8 ∧
      1/2 ≤ φ ((a.X j.val t - meshCenter k u) / meshWidth 0 k) := by
  intro j
  have hd := a.group_distance hc hw.1 ht hY hN j.property (hv j.val)
  have he := a.group_cell (I := {j.val}) (u := u) hx hq hφ hl hw
    (by simpa only [Finset.mem_singleton,forall_eq] using hd) j.val (Finset.mem_singleton_self _)
  refine ⟨he,hφ.lower _ ?_⟩
  rw [mem_Icc,le_div_iff₀ hw.1,div_le_iff₀ hw.1]
  constructor <;> linarith only [abs_le.mp he]

end Glass.TrialBand
