import SyncScale12

/-! Choose the scalar factors after the comparison lower bound, then
choose the two growing dimensions and a mesh for each joint trial. -/
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology
namespace Glass.Green12
open New12 New12.Trains Relay12 Stitch12 IncidentStrip12

variable {γ J G K Z C D R s η ε β σ b c H B L : ℝ} {j : ℕ} {f : Profile}

theorem scales_for_join (hg : 1 < γ) (C D R : ℝ)
    (hs : 0 < s) (hs' : s ≤ 1) (hη : 0 < η) (hε : 0 < ε) (hβ : 0 < β) (hσ : 0 < σ) :
    ∃ c b₀ : ℝ, 0 < c ∧ c ≤ ε ∧ c ≤ η ∧ c ≤ 1/4 ∧ 0 < b₀ ∧ b₀ ≤ c ∧
      b₀ ≤ s*c ∧ b₀ ≤ β ∧ C*√c ≤ 1/2 ∧ D^6*c^4 ≤ σ^2 ∧
      (2*R)*(3+totalFactor γ C D)*√c < shockCoeff γ / 4 ∧
      ∀ b, 0 < b → b ≤ b₀ → c*b ≤ η ∧ D*(c*b) ≤ 1 := by
  have h₁ : Tendsto (fun t : ℝ => √t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [sqrt_zero] using
      (continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have ht₀ : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun t : ℝ => D^6*t^4) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (ht₀.pow 4).const_mul (D^6)
  have small : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ ε ∧ t ≤ η ∧ t ≤ 1/4 ∧
      C*√t ≤ 1/2 ∧ D^6*t^4 ≤ σ^2 ∧
      (2*R)*(3+totalFactor γ C D)*√t < shockCoeff γ / 4 ∧ D*t ≤ 1 := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := ht₀
    have h₃ : 0 < shockCoeff γ / 4 := div_pos (shockCoeff_pos hg) (by norm_num)
    have h₄ : Tendsto (fun t : ℝ => C*√t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using h₁.const_mul C
    have h₅ : Tendsto (fun t : ℝ => (2*R)*(3+totalFactor γ C D)*√t)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using h₁.const_mul ((2*R)*(3+totalFactor γ C D))
    have h₆ : Tendsto (fun t : ℝ => D*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using ht.const_mul D
    filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hε),
      ht.eventually (gt_mem_nhds hη),ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
      h₄.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      h₂.eventually (gt_mem_nhds (pow_pos hσ 2)),h₅.eventually (gt_mem_nhds h₃),
      h₆.eventually (gt_mem_nhds one_pos)] with t ht' he ha hc hc' hd hf hd'
    exact ⟨ht',he.le,ha.le,hc.le,hc'.le,hd.le,hf,hd'.le⟩
  obtain ⟨t,ht,he,ha,hc,hc',hd,hf,hd'⟩ := small.exists
  have hbc : min (s*t) β ≤ t :=
    (min_le_left _ _).trans (mul_le_of_le_one_left ht.le hs')
  refine ⟨t,min (s*t) β,ht,he,ha,hc,by positivity,hbc,min_le_left _ _,min_le_right _ _,hc',hd,hf,?_⟩
  intro b hb hb'
  have hb₁ : b ≤ 1 := (hb'.trans hbc).trans (hc.trans (by norm_num))
  refine ⟨(mul_le_of_le_one_right ht.le hb₁).trans ha,?_⟩
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hd' hb.le).trans (by simpa using hb₁)
  

theorem sequence_for_join (hC : 0 ≤ C) (D₀ : ℝ) (hD : D₀ ≤ D)
    (hs : C*√c ≤ 1/2) (hd : D*(c*b) ≤ 1)
    (hr : errorFactor γ C D ≤ R)
    (hcut : (2*R)*(3+totalFactor γ C D)*√c < shockCoeff γ / 4)
    (h : ∀ n m : ℕ, 0 < n → 0 < m → ∃ k : ℕ, n+1 ≤ k ∧
        HasJointData γ b c J G K Z C D R (4*b) H B L (meshWidth 0 ((n+1)*k)) 0 n j m f) :
    ∃ (m N : ℕ → ℕ) (w e : ℕ → ℝ),
      (∀ i, 0 < m i) ∧ Tendsto m atTop atTop ∧
      Tendsto w atTop (𝓝 0) ∧ Tendsto N atTop atTop ∧
      (∀ i, 0 ≤ e i) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ i, ∃ G C D : ℝ, 0 ≤ C ∧ D₀ ≤ D ∧ C*√c ≤ 1/2 ∧ D*(c*b) ≤ 1 ∧
        errorFactor γ C D ≤ R ∧ (2*R)*(3+totalFactor γ C D)*√c < shockCoeff γ / 4 ∧
        HasJointData γ b c J G K Z C D R (4*b) H B L (w i) (e i) (m i) j (N i) f := by
  choose k hk ha using fun i : ℕ => h (i+1) (i+1) (Nat.succ_pos i) (Nat.succ_pos i)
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
  exact ⟨fun i => i+1,fun i => i+1,fun i => meshWidth 0 ((i+1+1)*k i),fun _ => 0,
    Nat.succ_pos,hi,hw.comp ht,hi,fun _ => le_rfl,tendsto_const_nhds,
    fun i => ⟨G,C,D,hC,hD,hs,hd,hr,hcut,ha i⟩⟩


end Glass.Green12

