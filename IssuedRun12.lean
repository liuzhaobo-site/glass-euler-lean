import RunCost12
import IssuedFinite12

/-! Final forward-family reduction to a comparison estimate on
two actual piecewise affine front histories. -/
noncomputable section
open Set Real MeasureTheory Filter Metric
open scoped Topology
namespace Glass.Green12
open New12 New12.Trains Relay12 Stitch12 Launch12 IncidentStrip12 Controlled
open TrainMesh12 Initial12 Evolution12
variable {γ : ℝ}

theorem issued_comparison (hg : 1 < γ) (hcost : SmallComparison γ) :
    ∃ J G K Z C s η : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 1 ≤ K ∧ 0 < Z ∧
      0 < C ∧ 0 < s ∧ s ≤ 1 ∧ 0 < η ∧
    ∀ {b c : ℝ}, 0 < c → c ≤ η → 0 < b → b ≤ s*c →
    ∀ {A : Type*} [TopologicalSpace A] {n j : ℕ} {f : Profile}
      (u : A → Strengths n) (x : A → Locations j n),
      0 < n → 0 < j → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f → Continuous u → Continuous x →
      (∀ a, ‖u a‖ ≤ √c*b) →
      ∃ (y : A → Locations j n) (run : ∀ a, Issued γ b c J G K Z j f (u a) (x a)),
        Continuous y ∧ Continuous (fun a => pairs n γ ((run a).P 5)) ∧
        Continuous (fun a => IncidentStrip12.ent n γ ((run a).P 5)) ∧
        ∀ a, y a = x a → (run a).recorded C := by
  let K₀ := Metric.closedBall (Initial12.base γ) 1
  have hk₀ : IsCompact K₀ := isCompact_closedBall _ _
  obtain ⟨D,ε,H⟩ := Initial12.box hg hk₀
    (mem_of_superset (Metric.ball_mem_nhds _ zero_lt_one) Metric.ball_subset_closedBall)
  obtain ⟨K₁,R₁,C,B,L,R,Z,J,G,K,s,η,hk₁,hR₁,hC,hB,hL,hR,hZ,hJ,hG,hK,hs,hs',hη,go⟩ :=
    issued_finite H hk₀
  obtain ⟨α,hα,htrain⟩ := hcost K₀ hk₀
  obtain ⟨β,hβ,hunit⟩ := hcost K₁ hk₁
  have hrec : 0 < Passage.recordScale γ L B C R :=
    (show 0 < 2*R by linarith).trans_le ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨J,G,K,Z,Passage.recordScale γ L B C R,s,
    min η (min 1 (min (α/(2*(8+B))) (β/R₁))),hJ,hG,hK,hZ,hrec,hs,hs',by positivity,?_⟩
  intro b c hc hc' hb hb' A inst n j f u x hn hj hj' hf hu hx ha
  obtain ⟨hcη,hc₁,hcα,hcβ⟩ : c ≤ η ∧ c ≤ 1 ∧ c ≤ α/(2*(8+B)) ∧ c ≤ β/R₁ := by
    simpa only [le_min_iff] using hc'
  have hbc := hb'.trans (mul_le_of_le_one_left hc.le hs')
  have h₁ := (le_div_iff₀' (by positivity : 0 < 2*(8+B))).mp (hbc.trans hcα)
  have h₂ := (le_div_iff₀' hR₁).mp hcβ
  refine go hc hcη hb hb' ?_ u x hn hj hj' hf hu hx ha ?_
  · intro k hk
    have hG' := zero_lt_one.trans_le hG
    have hr : G^k*(c*b/G^5) ≤ c*b :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG hk.le)
        (by positivity : 0 ≤ c*b/G^5)).trans_eq (mul_div_cancel₀ _ (by positivity : G^5 ≠ 0))
    have hh := hr.trans (mul_le_of_le_one_right hc.le (hbc.trans hc₁))
    obtain ⟨M,hM,est⟩ := (hunit _ (by positivity : 0 < R₁*(G^k*(c*b/G^5)))
      ((mul_le_mul_of_nonneg_left hh hR₁.le).trans h₂)).1
    exact ⟨M,hM,est.unit⟩
  · obtain ⟨M,_,est⟩ := (htrain _ (by positivity) h₁).2
    exact ⟨M,est.train⟩

end Glass.Green12
