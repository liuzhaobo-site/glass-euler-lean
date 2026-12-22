import RNSquare12
import ScaleAtom12
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! At a common Lebesgue point of the pressure polar factor and the entropy
density, tangent convergence identifies the Radon–Nikodym derivative. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.JumpSign12
open New12 EntropyLocal12
variable {γ L T ρ s : ℝ} {u v p : State} {U : Path} {φ : Test} {z : Plane}
    {μ ν : Measure Plane} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem tangent_scalar (hz : z ∈ strip L T)
    (hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ν.real (closedBall z r) ≤ C*r)
    (hφ : IsTest 2 2 φ) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0))
    {f : Plane → ℝ} (hf : Integrable f ν) (hp : LebesguePoint ν f z)
    {d : Test → ℝ} (he : ∀ ψ : Test, IsTest L T ψ → d ψ = ∫ y, ψ y * f y ∂ν)
    {a : ℝ} (ha : Tendsto (fun n => (r n)⁻¹ * d (atomTest z φ (r n))) atTop (𝓝 a)) :
    Tendsto (fun n => ((r n)⁻¹ * (∫ y, atomTest z φ (r n) y ∂ν)) * f z) atTop (𝓝 a) := by
  obtain ⟨B,hB⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
  have hbp := (norm_nonneg _).trans (hB z)
  have h := square_error (φ:=atomTest z φ) hf hp hC hbp (by
    filter_upwards [atom_test hz hφ] with t ht
    exact ⟨ht.1.1.continuous,ht.2.1,fun _ => hB _⟩)
  have h' := ha.sub (h.comp hr)
  rw [sub_zero] at h'
  apply h'.congr'
  filter_upwards [hr.eventually (atom_test hz hφ)] with n hn
  simp only [Function.comp_apply,he _ hn.1,sub_sub_cancel]

theorem density_of_tangent (hg : 1 < γ) (ha : Admissible γ L T U)
    (hb : Budget L T p ρ U) (hz : z ∈ strip L T)
    (hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ν.real (closedBall z r) ≤ C*r)
    (he : ∀ ψ : Test, IsTest L T ψ → derivTest L T (entField γ U) (1,0) ψ = ∫ y, ψ y ∂μ)
    (hac : μ ≪ ν) {g : Plane → ℝ} (hi : Integrable g ν) (hg' : |g z| = 1)
    (hp : ∀ ψ : Test, IsTest L T ψ → derivTest L T (logP γ U) (0,1) ψ = ∫ y, ψ y * g y ∂ν)
    (hl : LebesguePoint ν g z) (hrn : LebesguePoint ν (fun y => (μ.rnDeriv ν y).toReal) z)
    (hu : Physical γ u) (hv : Physical γ v) (hne : u ≠ v) (hs : s ≠ 0)
    (ht : Tangent U z (frontPath s (1-s) u v)) :
    let b := |Real.log (pressure γ v)-Real.log (pressure γ u)|
    0 < b ∧ (μ.rnDeriv ν z).toReal = |s| * jump γ b / b := by
  intro b
  let f := fun y => (μ.rnDeriv ν y).toReal
  have hf : Integrable f ν := by
    simpa only [mul_one] using (integrable_toReal_rnDeriv_mul_iff hac).mpr
      (integrable_const (μ:=μ) (1:ℝ))
  have he' (ψ : Test) (h : IsTest L T ψ) :
      derivTest L T (entField γ U) (1,0) ψ = ∫ y, ψ y * f y ∂ν := by
    rw [he _ h,← integral_toReal_rnDeriv_mul hac]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  obtain ⟨φ,hφ,hn,he₀⟩ := centre_test
  let I := ∫ t in Ioo (0:ℝ) 2, φ (t,1-s+s*t)
  have hI : 0 < I := line_pos hφ hn he₀ (fun t => (t,1-s+s*t)) (by fun_prop)
    (by simp) (fun _ hy => hy.1)
  obtain ⟨r,hr,h₁,h₂⟩ := atom_limit_derivs hg ha hb hz ht hφ
  have hS := tangent_scalar hz hC hφ hr hf hrn he' h₁
  have hP := tangent_scalar hz hC hφ hr hi hl hp h₂
  let e := -s * (entropy γ v - entropy γ u)
  let q := Real.log (pressure γ v)-Real.log (pressure γ u)
  have hcross : e * I * g z = q * I * f z := by
    refine tendsto_nhds_unique (hS.mul_const (g z)) ?_
    refine (hP.mul_const (f z)).congr' (Eventually.of_forall fun n => ?_)
    exact mul_right_comm _ _ _
  obtain ⟨hrh,hliu⟩ := tangent_liu hg ha hb hz hu hv hne ht
  have hepos := (jump_all_pairs hg hu hv hrh).mp
    ((liu_entropy hg hu hv hne hs hrh).1.mp (hliu.resolve_left hs))
  obtain ⟨hb',hd,_⟩ := production_density hg hu hv hne hs hrh hepos
  have ho : e * g z = q * f z :=
    mul_right_cancel₀ hI.ne' (by rw [mul_right_comm e,mul_right_comm q]; exact hcross)
  have hnorm := congrArg abs ho
  rw [abs_mul e,abs_mul q,abs_of_nonneg (show 0 ≤ e from hepos),hg',mul_one,
    abs_of_nonneg (show 0 ≤ f z from ENNReal.toReal_nonneg)] at hnorm
  refine ⟨hb',Eq.trans ?_ hd⟩
  exact (eq_div_iff hb'.ne').mpr ((mul_comm (f z) |q|).trans hnorm.symm)

end Glass.JumpSign12
