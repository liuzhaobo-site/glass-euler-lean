import ArcPaper12
import PaperScale12

/-! Exact Euclidean two-coordinate gaps for (6.5), M=√c b³, and
the same number of principal waves and coarse samples. -/
noncomputable section
open Set Real MeasureTheory Filter Metric
open scoped Topology
namespace Glass.Green12
open New12 New12.Trains Relay12 Stitch12 IncidentStrip12
open Reverse12.Weighted.RateMap Evolution12

set_option maxHeartbeats 360000 in
theorem euclidean_scaled_from_components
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
  obtain ⟨c,b₀,hc,hcε,hcη,hc₄,hb₀,hb₁,hbs,hbβ,hsmall,hσ',_,hcut,amp⟩ :=
    common_scale hg C D R hs hs' (lt_min hη₁ hη₂)
      (lt_min hε (by positivity : 0 < 1/(2*D^6+1))) hβ hσ
  have hscale : D^6*c^4 ≤ (√(c/2))^2 := by
    rw [sq_sqrt (by positivity : 0 ≤ c/2)]
    have hdc : 2*D^6*c ≤ 1 := by
      linarith only [hc,(le_div_iff₀ (by positivity : 0 < 2*D^6+1)).mp
        ((le_min_iff.mp hcε).2)]
    have hc' : c^3 ≤ c := pow_le_of_le_one hc.le (by linarith only [hc₄]) (by decide)
    linarith only [hc',mul_le_mul_of_nonneg_right hdc (pow_nonneg hc.le 3)]
  refine ⟨c,s*c,b₀,2048,B,L,hc,(le_min_iff.mp hcε).1,mul_pos hs hc,hb₀,hb₁,by norm_num,hB.le,?_⟩
  intro b hb hb' j hj hj' f hf
  have hbc := hb'.trans hb₁
  have hsc := mul_le_of_le_one_left hc.le hs'
  have hn' : Near 1 (reference γ) (c*j*b^3) f :=
    ⟨hf.1,hf.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsc (Nat.cast_nonneg j))
        (by positivity)))⟩
  obtain ⟨hcb,hd⟩ := amp b hb hb'
  refine ⟨4*b,by positivity,le_rfl,?_⟩
  apply common_sequence (G := G) hC.le D₀ (show D₀ ≤ D from le_max_left _ _) hsmall hd
    (le_max_right R₀ _) hcut
  intro n hn
  filter_upwards [back hn (Nat.succ_pos n) hb (hb'.trans hbβ) hσ' hR] with k hback
  obtain ⟨hk,U,hU,hU',A,hA,hconv,hne,rev⟩ := hback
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
  let u₀ := fun x => pairs n γ ((run x).P 5)
  have hbudget (v) (h : y v = places v) :
      (∑ i, meshInput k (arcSamples ∘ u₀) c b v i) ≤ (√c*b^3)^2 := by
    have h₀ := budget hn hj hk' hb hbc hc₄ (hcb.trans (min_le_right _ _))
      hC.le (show D₁ ≤ D from le_max_right _ _) hsmall hd hscale run v (hrec v h)
    refine ((arc_total u₀ v hk' hb hc).trans
      (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
    rw [mul_pow,mul_pow (√c),sq_sqrt hc.le,sq_sqrt (by positivity : 0 ≤ c/2)]
    ring
  obtain ⟨r⟩ := rev hc y (arcSamples ∘ u₀) (arc_continuous.comp hpair) hbudget
  exact ⟨hk,coupled_data hg hn hA hconv hne y run hy hpair hent hrec (restoreInput hb hc r)⟩

end Glass.Green12
