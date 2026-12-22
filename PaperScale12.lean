import ScaleWindow12
import IssuedRun12
import BackFamily12
import GridBudget12

/-! Literal common normalization of (6.4)–(6.6) and (9.1).
The sample count and the number of principal waves are both n+1.
The relative mass parameter is √c, so M = √c b³. -/
noncomputable section
open Set Filter Real MeasureTheory Metric
open scoped Topology
namespace Glass.Green12
open New12 New12.Trains Relay12 Stitch12 IncidentStrip12
open Reverse12.Weighted.RateMap Evolution12

variable {γ J G K Z C D R s η ε β σ b c H B L : ℝ} {j : ℕ} {f : Profile}

theorem common_scale (hg : 1 < γ) (C D R : ℝ)
    (hs : 0 < s) (hs' : s ≤ 1) (hη : 0 < η) (hε : 0 < ε) (hβ : 0 < β) (hσ : 0 < σ) :
    ∃ c b₀ : ℝ, 0 < c ∧ c ≤ ε ∧ c ≤ η ∧ c ≤ 1/4 ∧ 0 < b₀ ∧ b₀ ≤ c ∧
      b₀ ≤ s*c ∧ b₀ ≤ β ∧ C*√c ≤ 1/2 ∧ √c ∈ Ioc (0:ℝ) σ ∧ D^6*c^4 ≤ (√c)^2 ∧
      (2*R)*(3+totalFactor γ C D)*√c < shockCoeff γ / 4 ∧
      ∀ b, 0 < b → b ≤ b₀ → c*b ≤ η ∧ D*(c*b) ≤ 1 := by
  have hd : 0 < 1/(D^6+1) := by positivity
  obtain ⟨c,b₀,hc,hc',hcη,hc₄,hb₀,hb₁,hbs,hbβ,hsmall,_,hcut,amp⟩ :=
    scales_for_join hg C D R hs hs' hη (lt_min hε (lt_min (pow_pos hσ 2) hd)) hβ hσ
  simp only [le_min_iff] at hc'
  refine ⟨c,b₀,hc,hc'.1,hcη,hc₄,hb₀,hb₁,hbs,hbβ,hsmall,
    ⟨sqrt_pos.mpr hc,(sqrt_le_iff.mpr ⟨hσ.le,hc'.2.1⟩)⟩,?_,hcut,amp⟩
  rw [sq_sqrt hc.le]
  have hdc : D^6*c ≤ 1 := by
    linarith only [hc,(le_div_iff₀ (by positivity : 0 < D^6+1)).mp hc'.2.2]
  have hcl : c^3 ≤ c := pow_le_of_le_one hc.le (by linarith only [hc₄]) (by decide : 3 ≠ 0)
  exact (show D^6*c^4 ≤ c^3 by
    linarith only [mul_le_mul_of_nonneg_right hdc (pow_nonneg hc.le 3)]).trans hcl

theorem common_sequence (hC : 0 ≤ C) (D₀ : ℝ) (hD : D₀ ≤ D)
    (hs : C*√c ≤ 1/2) (hd : D*(c*b) ≤ 1)
    (hr : errorFactor γ C D ≤ R)
    (hcut : (2*R)*(3+totalFactor γ C D)*√c < shockCoeff γ / 4)
    (h : ∀ n : ℕ, 0 < n → ∀ᶠ k : ℕ in atTop, n+1 ≤ k ∧
        HasJointData γ b c J G K Z C D R (4*b) H B L (meshWidth 0 ((n+1)*k)) 0 n j (n+1) f) :
    ∃ (m N : ℕ → ℕ) (w e : ℕ → ℝ),
      (∀ i, 0 < m i) ∧ Tendsto m atTop atTop ∧
      Tendsto w atTop (𝓝 0) ∧ Tendsto N atTop atTop ∧
      (∀ i, 0 ≤ e i) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ i, ∃ G C D : ℝ, 0 ≤ C ∧ D₀ ≤ D ∧ C*√c ≤ 1/2 ∧ D*(c*b) ≤ 1 ∧
        errorFactor γ C D ≤ R ∧ (2*R)*(3+totalFactor γ C D)*√c < shockCoeff γ / 4 ∧
        HasJointData γ b c J G K Z C D R (4*b) H B L (w i) (e i) (m i) j (N i) f := by
  choose k hk ha using fun i : ℕ => (h (i+1) (Nat.succ_pos i)).exists
  have hi : Tendsto (fun i : ℕ => i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  have hw : Tendsto (fun N : ℕ => meshWidth 0 N) atTop (𝓝 0) := by
    simpa [meshWidth] using (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 8))
  have ht : Tendsto (fun i : ℕ => (i+1+1)*k i) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) hi
    change i+1 ≤ (i+1+1)*k i
    rw [Nat.succ_mul]
    exact ((Nat.le_succ _).trans (hk i)).trans (Nat.le_add_left _ _)
  exact ⟨fun i => i+1,fun i => i+1+1,fun i => meshWidth 0 ((i+1+1)*k i),fun _ => 0,
    Nat.succ_pos,hi,hw.comp ht,tendsto_atTop_mono (fun i => Nat.le_succ _) hi,fun _ => le_rfl,tendsto_const_nhds,
    fun i => ⟨G,C,D,hC,hD,hs,hd,hr,hcut,ha i⟩⟩

set_option maxHeartbeats 230000 in
theorem paper_scaled_from_components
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
  obtain ⟨c,b₀,hc,hcε,hcη,hc₄,hb₀,hb₁,hbs,hbβ,hsmall,hσ',hscale,hcut,amp⟩ :=
    common_scale hg C D R hs hs' (lt_min hη₁ hη₂) hε hβ hσ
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
  obtain ⟨r⟩ := rev hc y (fun x => pairs n γ ((run x).P 5)) hpair
    (fun v h => budget hn hj hk' hb hbc hc₄ (hcb.trans (min_le_right _ _))
      hC.le (show D₁ ≤ D from le_max_right _ _) hsmall hd hscale run v (hrec v h))
  exact ⟨hk,coupled_data hg hn hA hconv hne y run hy hpair hent hrec r⟩


end Glass.Green12
