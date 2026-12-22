import ScaleWindow12
import IssuedRun12
import BackFamily12
import GridBudget12

/-! The record coefficient and both comparison factors are fixed before
the matching radius. All three trial components are evaluated on one
compact convex domain, with the reverse update applied to the actual
incoming profile of the five transfers. -/
noncomputable section
open Set Filter Real MeasureTheory Metric
open scoped Topology
namespace Glass.Green12
open New12 New12.Trains Relay12 Stitch12 IncidentStrip12
open Reverse12.Weighted.RateMap Evolution12

set_option maxHeartbeats 230000 in
theorem scaled_from_components
    (forward : ∀ γ : ℝ, 1 < γ → SmallComparison γ)
    (reverse : ∀ γ : ℝ, 1 < γ → BackFamily γ 2048) : ScaledTrials := by
  intro γ hg
  obtain ⟨J,G,K,Z,C,s,η₁,hJ,_,hK,hZ,hC,hs,hs',hη₁,issue⟩ :=
    issued_comparison hg (forward γ hg)
  obtain ⟨η₂,D₁,hη₂,hD₁,budget⟩ := issued_budget hg hJ hK hZ
  obtain ⟨β,R₀,L,B,σ,hβ,hR₀,hL,hB,hσ,_,back⟩ := reverse γ hg
  refine ⟨J,K,Z,hJ,hK,hZ,?_⟩
  intro D₀ _
  let D := max D₀ D₁
  let R := max R₀ (errorFactor γ C D)
  have hR : R₀ ≤ R := le_max_left _ _
  refine ⟨R,hR₀.trans_le hR,?_⟩
  intro ε hε
  obtain ⟨c,b₀,hc,hcε,hcη,hc₄,hb₀,hb₁,hbs,hbβ,hsmall,hscale,hcut,amp⟩ :=
    scales_for_join hg C D R hs hs' (lt_min hη₁ hη₂) hε hβ hσ
  refine ⟨c,s*c,b₀,2048,B,L,hc,hcε,mul_pos hs hc,hb₀,hb₁,by norm_num,hB.le,?_⟩
  intro b hb hb' j hj hj' f hf
  have hbc := hb'.trans hb₁
  have hsc := mul_le_of_le_one_left hc.le hs'
  have hn' : Near 1 (reference γ) (c*j*b^3) f :=
    ⟨hf.1,hf.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsc (Nat.cast_nonneg j))
        (by positivity)))⟩
  obtain ⟨hcb,hd⟩ := amp b hb hb'
  refine ⟨4*b,by positivity,le_rfl,?_⟩
  apply sequence_for_join (G := G) hC.le D₀ (show D₀ ≤ D from le_max_left _ _) hsmall hd
    (le_max_right R₀ _) hcut
  intro n m hn hm
  obtain ⟨k,hk,U,hU,hU',A,hA,hconv,hne,rev⟩ :=
    (back hn hm hb (hb'.trans hbβ) ⟨hσ,le_rfl⟩ hR).exists
  let u := fun x : Coupled n j c b A => x.val.1
  have hu : Continuous u := continuous_subtype_val.fst
  have hx : Continuous (places (n := n) (j := j) (c := c) (b := b) (A := A)) :=
    readLocations_continuous.comp (continuous_subtype_val.snd.subtype_mk _)
  have hstrength (x : Coupled n j c b A) : ‖u x‖ ≤ √c*b := by
    have h := mem_closedBall.mp x.property.1
    simpa only [dist_zero_right] using h
  obtain ⟨y,run,hy,hpair,hent,hrec⟩ :=
    issue hc (hcη.trans (min_le_left _ _)) hb (hb'.trans hbs) u places
      hn hj hj' hn' hu hx hstrength
  have hk' : 0 < k := by omega
  obtain ⟨r⟩ := rev hc y (fun x => pairs n γ ((run x).P 5)) hpair
    (fun v h => budget hn hj hk' hb hbc hc₄ (hcb.trans (min_le_right _ _))
      hC.le (show D₁ ≤ D from le_max_right _ _) hsmall hd hscale run v (hrec v h))
  exact ⟨k,hk,coupled_data hg hn hA hconv hne y run hy hpair hent hrec r⟩

theorem all_from_components
    (forward : ∀ γ : ℝ, 1 < γ → SmallComparison γ)
    (reverse : ∀ γ : ℝ, 1 < γ → BackFamily γ 2048) :
    TerminationTarget ∧ UniformLocalTarget12 ∧ GlobalTarget :=
  all_of_scaled_trials (scaled_from_components forward reverse)


end Glass.Green12

