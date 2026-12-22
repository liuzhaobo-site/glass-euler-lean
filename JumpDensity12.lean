import RNAtoms12
import ShockCarrier12

/-! The entropy production is carried by moving jumps. Conversely,
at pressure-a.e. such discontinuity the Radon–Nikodym derivative is
strictly positive and takes the precise value in §3. -/
noncomputable section
open Set MeasureTheory Filter Metric
namespace Glass.JumpSign12
open New12 EntropyLocal12
variable {γ L T ρ : ℝ} {p : State} {U : Path} {μ ν : Measure Plane}

def MovingJumpAt (γ L T : ℝ) (U : Path) (z : Plane) : Prop :=
  z ∈ strip L T ∧ ∃ u v : State, ∃ s : ℝ, Physical γ u ∧ Physical γ v ∧
    u ≠ v ∧ s ≠ 0 ∧ Tangent U z (frontPath s (1-s) u v)

def JumpLaw (γ L T : ℝ) (U : Path) (μ ν : Measure Plane) : Prop :=
  μ ≪ ν ∧ (∀ᵐ z ∂μ, z ∈ strip L T ∧ ShockAtom γ L U z.1 z.2) ∧
    ∀ᵐ z ∂ν, TangentDensity γ L T U μ ν z ∧
      (0 < (μ.rnDeriv ν z).toReal ↔ MovingJumpAt γ L T U z)

theorem jump_law (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (ha : Admissible γ L T U)
    (hm : VariationMeasure L T (entField γ U) (1,0) μ)
    (hn : VariationMeasure L T (logP γ U) (0,1) ν)
    (hac : μ ≪ ν)
    (polar : ∃ g : Plane → ℝ, Integrable g ν ∧ (∀ z, |g z| = 1) ∧
      ∀ ψ : Test, IsTest L T ψ → derivTest L T (logP γ U) (0,1) ψ = ∫ y, ψ y * g y ∂ν) :
    JumpLaw γ L T U μ ν := by
  have : IsFiniteMeasure μ := hm.1
  have : IsFiniteMeasure ν := hn.1
  have hs := shock_carrier hg hL hT hr hk hb ha hm
  refine ⟨hac,hs,?_⟩
  filter_upwards [tangent_density_ae hg hL hT hr hk hb ha hm hn hac polar,
    Measure.ae_rnDeriv_ne_zero_imp_of_ae (ν:=ν) hs] with z hd hz
  refine ⟨hd,?_,?_⟩
  · intro h
    obtain ⟨he,_,u,v,s,hne,hsp,hu,hv,_,ht,_⟩ := hz (by intro h'; simp [h'] at h)
    exact ⟨he,u,v,s,hu,hv,hne,hsp,ht⟩
  rintro ⟨he,u,v,s,hu,hv,hne,hsp,ht⟩
  obtain ⟨hp,hval⟩ := hd he u v s hu hv hne hsp ht
  rw [hval]
  exact div_pos (mul_pos (abs_pos.mpr hsp) (jump_pos hg hp)) hp

end Glass.JumpSign12
