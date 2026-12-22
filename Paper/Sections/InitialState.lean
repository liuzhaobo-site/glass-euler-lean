import Paper.Sections.AllocationTrial

/-! The initial spatial equation and the prescribed mean determine the initial
state in the open mesh whenever all input densities vanish there. -/

open MeasureTheory Set
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H γ : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {p : State} {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
    {R : ℝ → Labels ι κ ν → GasMatrix}

theorem BookMotion.initial_state (hm : BookMotion a d k γ p U A v m R)
    (hH : 0 ≤ H) (ha : ∀ x ∈ Ioo (0:ℝ) 1, ∀ l, a.labelDensity 0 x l = 0)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∀ i, d.labelDensity 0 x i = 0)
    (hk : ∀ r, k.m r 0 = 0) :
    ∀ x ∈ Ioo (0:ℝ) 1, stateMatrix γ (U 0 x) = stateMatrix γ p := by
  have ht : (0:ℝ) ∈ Icc 0 H := left_mem_Icc.mpr hH
  let Z := fun x => stateMatrix γ (U 0 x)
  have hz (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt Z 0 x := by
    have hq (n : Labels ι κ ν) : bandsQ a d k 0 n x = 0 := by
      rcases n with (l|i)|r
      · exact ha x hx l
      · exact hd x hx i
      · change k.labelDensity 0 x r = 0
        rw [TrialBand.labelDensity, hk, zero_mul]
    simpa [mixR, hq, Z] using hm.spatial 0 ht x
  intro x hx
  have he : EqOn (fun _ => Z x) Z (Ioo (0:ℝ) 1) := by
    intro y hy
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hz t ht).differentiableAt.differentiableWithinAt)
      (fun {t} ht => (hz t ht).deriv) hx hy
  calc
    Z x = ∫ _y in Ioo (0:ℝ) 1, Z x := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1),
        sub_zero, one_smul]
    _ = ∫ y in Ioo (0:ℝ) 1, Z y := setIntegral_congr_fun measurableSet_Ioo he
    _ = A 0 := hm.mean 0 ht
    _ = _ := hm.start

theorem BookMotion.initial_physical (hm : BookMotion a d k γ p U A v m R)
    (hg : 1 < γ) (hp : Physical γ p) (hH : 0 ≤ H)
    (ha : ∀ x ∈ Ioo (0:ℝ) 1, ∀ l, a.labelDensity 0 x l = 0)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∀ i, d.labelDensity 0 x i = 0)
    (hk : ∀ r, k.m r 0 = 0) :
    ∀ x ∈ Ioo (0:ℝ) 1, U 0 x = p := by
  intro x hx
  have he := congrArg (stateMatrixInverse γ) (hm.initial_state hH ha hd hk x hx)
  rwa [stateMatrixInverse_left hg (hm.physical 0 (left_mem_Icc.mpr hH) x),
    stateMatrixInverse_left hg hp] at he

end Glass
