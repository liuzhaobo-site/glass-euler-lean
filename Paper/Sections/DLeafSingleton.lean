import Paper.Sections.DLeafSupport
import Paper.Sections.PrincipalCost

/-! §9.3. A single right-family shock has neither a speed nor a generator
error. The spatial test is zero outside the physical interval. -/
open MeasureTheory Set Real
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem d_leaf_singleton {γ B : ℝ} {P : GasMatrix} (hg : 1 < γ)
    (hh : P 0 0 ≠ 0) (hs : P 2 2 ≠ 0) (hB : 0 < B) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ H t p v S a b m d : ℝ, a ≤ b → b-a ≤ d → m ≤ δ →
    ∀ (q τ : ℝ → ℝ) (ψ : Test) (Z R : ℝ → GasMatrix) (A : GasMatrix) (c : ℝ),
    Continuous q → (∫ x in a..b, q x) = m → (∀ x ∉ Ioo a b, q x = 0) → UnitTest 1 H ψ →
    ContinuousOn R (Icc a b) → ContinuousOn τ (Icc a b) →
    (∀ x ∈ Icc a b, HasDerivAt Z (Z x * R x) x) → Z a = gasMatrix γ p v S →
    A = shockField γ 1 m → c = -acousticC γ p S * chi γ (-m) → ‖A‖ ≤ B → |c| ≤ B →
    (∀ x ∈ Icc a b, 0 ≤ q x ∧ ‖Z x-P‖ ≤ δ ∧ 0 ≤ τ x ∧ ‖R x - q x • A‖ ≤ B*τ x) →
    ‖∫ x in Ioo (0:ℝ) 1, (q x * ψ (t,x)) • frozenTerm γ (Z x) A c‖ ≤
      C * (d*m + m*(∫ x in Icc a b, τ x)) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := principal_cost hg hh hs hB
  refine ⟨δ,C,hδ,hC,?_⟩
  intro H t p v S a b m d hab hba hm q τ ψ Z R A c hq hqm hqz hψ hr ht hz ha hA hc hb hv hpoint
  have htest : ContinuousOn (fun x => ψ (t,x)) (Icc a b) :=
    (hψ.1.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have he := h 1 (Or.inr rfl) p v S a b m d hab hm ({()} : Finset Unit) (fun _ => q)
    (fun x => ψ (t,x)) (fun _ _ => hq) (by simpa using hqm) htest Z (fun _ => A)
    (fun _ => c) R τ hr ht hz ha
  subst A c
  simp only [Finset.sum_singleton,neg_one_mul,sub_self,norm_zero,abs_zero,add_zero,mul_zero,
    Finset.mem_singleton] at he
  rw [hψ.restrict_interval (t:=t) hab (fun x hx => by simp [hx]) (fun x hx => by simp [hqz x hx]),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  exact he hb hv (fun _ _ => ⟨hb,hv⟩) (by
    intro x hx
    obtain ⟨hn,hz',ht',hr'⟩ := hpoint x hx
    have h₁ : |ψ (t,x) - ψ (t,a)| ≤ d := (hψ.space_lip t x a).trans (by
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact (show x-a ≤ d by linarith only [hx.2,hba]))
    exact ⟨by simp [hn],hψ.2.1 _,h₁,hz',ht',hr'⟩)

end Glass
