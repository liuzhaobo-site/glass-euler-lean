import Paper.Sections.RelativeFlux
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Primitive-coordinate compatibility for every smooth convex entropy pair.
We only use the differential relation on the open physical domain. -/
noncomputable section
open Filter
open scoped Topology
namespace Glass

def inChart (γ : ℝ) (E : State → ℝ) (τ v P : ℝ) : ℝ :=
  E (conserved γ (triple τ v P))

variable {γ : ℝ} {E Q : State → ℝ}

private theorem chartTriple_deriv {τ v P : ℝ → ℝ} {a b c x : ℝ}
    (ht : HasDerivAt τ a x) (hv : HasDerivAt v b x) (hp : HasDerivAt P c x) :
    HasDerivAt (fun t => triple (τ t) (v t) (P t)) (triple a b c) x := by
  have h : HasDerivAt (fun t => ![τ t,v t,P t]) ![a,b,c] x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact ht
    · exact hv
    · exact hp
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt x h

theorem entropy_chart_curve (hg : 1 < γ) (hq : EntropyPair γ E Q)
    {τ v P : ℝ → ℝ} {a b c x : ℝ} (ht : 0 < τ x) (hp : 0 < P x)
    (dt : HasDerivAt τ a x) (dv : HasDerivAt v b x) (dp : HasDerivAt P c x) :
    let A := fderiv ℝ E (conserved γ (triple (τ x) (v x) (P x)))
    HasDerivAt (fun t => inChart γ E (τ t) (v t) (P t))
      (A (triple a b ((c*τ x + P x*a)/(γ-1) + v x*b))) x ∧
    HasDerivAt (fun t => inChart γ Q (τ t) (v t) (P t))
      (A (triple (-b) c (c*v x + P x*b))) x := by
  let U := fun t => conserved γ (triple (τ t) (v t) (P t))
  have hu : Physical γ (U x) := by
    refine ⟨ht,?_⟩
    rw [show pressure γ (U x) = P x from pressure_conserved hg ht]
    exact hp
  have he := (hq.1.contDiffAt ((physical_open hg).mem_nhds hu)).differentiableAt (by simp)
  have hq' := (hq.2.1.contDiffAt ((physical_open hg).mem_nhds hu)).differentiableAt (by simp)
  have dk : HasDerivAt (fun t => v t ^ 2 / 2) (v x * b) x := by
    simpa [mul_assoc] using (dv.fun_pow 2).div_const 2
  have du : HasDerivAt U (triple a b ((c*τ x + P x*a)/(γ-1) + v x*b)) x :=
    chartTriple_deriv dt dv (((dp.mul dt).div_const (γ-1)).add dk)
  have df : HasDerivAt (flux γ ∘ U) (triple (-b) c (c*v x + P x*b)) x := by
    apply (chartTriple_deriv dv.neg dp (dp.mul dv)).congr_of_eventuallyEq
    filter_upwards [dt.continuousAt.eventually (lt_mem_nhds ht)] with t h
    rw [Function.comp_apply,flux,show pressure γ (U t) = P t from pressure_conserved hg h]
    rfl
  refine ⟨he.hasFDerivAt.comp_hasDerivAt x du,?_⟩
  have hh := hq'.hasFDerivAt.comp_hasDerivAt x du
  rw [hq.2.2.2 _ hu,ContinuousLinearMap.comp_apply,
    ((flux_diff hu).hasFDerivAt.comp_hasDerivAt x du).unique df] at hh
  exact hh

private theorem chart_velocity_flux (hg : 1 < γ) {τ : ℝ} (ht : 0 < τ) (P : ℝ) :
    triple (-1) 0 P = -triple 1 0 (P/(γ-1)) + (γ*P/τ) • triple 0 0 (τ/(γ-1)) := by
  ext i
  fin_cases i
  · change (-1 : ℝ) = -1 + γ*P/τ*0
    ring
  · change (0 : ℝ) = -0 + γ*P/τ*0
    ring
  · change P = -(P/(γ-1)) + γ*P/τ*(τ/(γ-1))
    have hd := sub_pos.mpr hg
    field_simp
    ring

theorem entropy_chart (hg : 1 < γ) (hq : EntropyPair γ E Q)
    {τ v P : ℝ} (ht : 0 < τ) (hp : 0 < P) :
    ∃ a b c : ℝ, HasDerivAt (fun t => inChart γ E t v P) a τ ∧
      HasDerivAt (fun t => inChart γ E τ t P) b v ∧
      HasDerivAt (fun t => inChart γ E τ v t) c P ∧
      HasDerivAt (fun t => inChart γ Q t v P) 0 τ ∧
      HasDerivAt (fun t => inChart γ Q τ t P) (-a + γ*P/τ*c) v ∧
      HasDerivAt (fun t => inChart γ Q τ v t) b P := by
  have hτ := entropy_chart_curve hg hq (x := τ) (τ := fun t => t)
    (v := fun _ => v) (P := fun _ => P) ht hp
    (hasDerivAt_id' τ) (hasDerivAt_const τ v) (hasDerivAt_const τ P)
  have hv := entropy_chart_curve hg hq (x := v) (τ := fun _ => τ)
    (v := fun t => t) (P := fun _ => P) ht hp
    (hasDerivAt_const v τ) (hasDerivAt_id' v) (hasDerivAt_const v P)
  have hP := entropy_chart_curve hg hq (x := P) (τ := fun _ => τ)
    (v := fun _ => v) (P := fun t => t) ht hp
    (hasDerivAt_const P τ) (hasDerivAt_const P v) (hasDerivAt_id' P)
  have hz : triple 0 0 0 = 0 := by ext i; fin_cases i <;> rfl
  simp only [mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add,neg_zero,zero_div,
    hz,map_zero] at hτ hv hP
  rw [chart_velocity_flux hg ht P,map_add,map_neg,map_smul,smul_eq_mul] at hv
  exact ⟨_,_,_,hτ.1,hv.1,hP.1,hτ.2,hv.2,hP.2⟩

end Glass
