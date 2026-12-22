import SpeedMismatch12
import CompactFrame12
/-! Uniform speed separation at a transverse crossing. The moving
profile itself supplies the reference state. -/
noncomputable section
open Set Real Filter
namespace Glass.MixedGrid12
open Interaction12

structure ErrorFrame (γ C : ℝ) (K : Set Triple) : Prop extends CompactFrame γ C K where
  connector : ∀ d i, ∀ p ∈ K, ∀ q, ‖q‖ ≤ 1 →
    |mismatch γ d i (p,q)| ≤ C*‖transversePart q i‖
  front : ∀ i p σ s δ, 0 ≤ δ → FrontAccuracy γ δ K p i σ s →
    |s-pureSpeed γ i p σ| ≤ C*δ

theorem error_frame {γ : ℝ} (hg : 1 < γ) {K : Set Triple} (hK : IsCompact K) :
    ∀ᶠ C : ℝ in atTop, ErrorFrame γ C K := by
  have ha : ∀ᶠ C : ℝ in atTop, ∀ d i, ∀ p ∈ K, ∀ q, ‖q‖ ≤ 1 →
      |mismatch γ d i (p,q)| ≤ C*‖transversePart q i‖ := by
    refine eventually_all.mpr fun d => eventually_all.mpr fun i => ?_
    obtain ⟨A,_,hA⟩ := mismatch_estimate hg hK d i
    filter_upwards [eventually_ge_atTop A] with C hc p hp q hq
    exact (hA p hp q hq).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have hb : ∀ᶠ C : ℝ in atTop, ∀ i p σ s δ, 0 ≤ δ → FrontAccuracy γ δ K p i σ s →
      |s-pureSpeed γ i p σ| ≤ C*δ := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨B,_,hB⟩ := physical_mismatch hg hK i
    filter_upwards [eventually_ge_atTop B] with C hc p σ s δ hd h
    exact (hB p σ s δ h).trans (mul_le_mul_of_nonneg_right hc hd)
  filter_upwards [compact_frame hg hK,ha,hb] with C hC h₁ h₂
  exact ⟨hC,h₁,h₂⟩

variable {γ C s g r α δ : ℝ} {K : Set Triple} {d : Bool}
  {i j : Fin 3} {p q : Triple} (b : ErrorFrame γ C K) (hg : 1 < γ)

include b hg in
theorem ErrorFrame.speed_zero (hp : p ∈ K) (i : Fin 3) (hα : |α| ≤ 1) :
    |pureSpeed γ i p α-Glass.fanSpeed γ i p| ≤ C* |α| := by
  have hC : 0 ≤ C := by linarith [b.scale]
  rw [← pureSpeed_zero]
  by_cases hi : i = 1
  · simp [pureSpeed,hi]
    positivity
  rw [pureSpeed_slope hg hi,sub_zero,abs_mul]
  exact mul_le_mul_of_nonneg_right
    (b.slope i (p,α,0) ⟨hp,abs_le.mp hα,by norm_num⟩) (abs_nonneg _)

include b hg in
theorem ErrorFrame.connector_near (hp : p ∈ K) (ha : anchor γ d p q ∈ K)
    (hq : ‖q‖ ≤ 1) (j : Fin 3) :
    |fanSpeed γ p q j-Glass.fanSpeed γ j (anchor γ d p q)| ≤ 3*C*‖q‖ := by
  have hC : 0 ≤ C := by linarith [b.scale]
  have he : |orient d * entry q j| ≤ ‖q‖ := by
    rw [abs_mul,show |orient d| = 1 by cases d <;> simp [orient],one_mul]
    exact entry_le q j
  have hc := b.connector d j p hp q hq
  have hf := b.speed_zero hg ha j (he.trans hq)
  have ht : ‖transversePart q j‖ ≤ 2*‖q‖ := by
    unfold transversePart
    refine (norm_sub_le _ _).trans ?_
    rw [waveSlot_norm]
    linarith [entry_le q j]
  refine (abs_sub_le _ (pureSpeed γ j (anchor γ d p q) (orient d*entry q j)) _).trans ?_
  refine (add_le_add hc hf).trans ?_
  linarith only [mul_le_mul_of_nonneg_left ht hC,mul_le_mul_of_nonneg_left he hC]

theorem gasSpeed_gap {γ : ℝ} (hg : 1 < γ) (p : Triple) {i j : Fin 3} (h : i < j) :
    Glass.fanSpeed γ i p + acousticC γ p.1 p.2.2 ≤ Glass.fanSpeed γ j p := by
  have hc := acousticC_pos hg p.1 p.2.2
  fin_cases i <;> fin_cases j <;> simp [Glass.fanSpeed] at h ⊢
  linarith

include b hg in
theorem ErrorFrame.separated
    (hp : p ∈ K) (ha : anchor γ d p q ∈ K) (hr : r ≤ 1) (hq : ‖q‖ ≤ r)
    (hd : 0 ≤ δ) (hd' : δ ≤ r) (hα : |α| ≤ r)
    (hG : 4*g*C ≤ 1) (hs : 5*C*r ≤ 3*g)
    (h : FrontAccuracy γ δ K (anchor γ d p q) i α s) (hj : j ≠ i) (v : ℝ) :
    sideDelta d j v i.castSucc * (fanSpeed γ p q j-s) ≤ -g := by
  have hC : 0 < C := by linarith [b.scale]
  let a := anchor γ d p q
  have h₁ : 4*g ≤ acousticC γ a.1 a.2.2 := by
    apply le_of_mul_le_mul_right _ hC
    exact hG.trans (b.sound a ha) |>.trans_eq (mul_comm _ _)
  have h₂ := (b.connector_near hg hp ha (hq.trans hr) j).trans
    (mul_le_mul_of_nonneg_left hq (by positivity))
  change |fanSpeed γ p q j-Glass.fanSpeed γ j a| ≤ 3*C*r at h₂
  have h₃ : |s-Glass.fanSpeed γ i a| ≤ 2*C*r := by
    refine (abs_sub_le _ (pureSpeed γ i a α) _).trans ?_
    refine (add_le_add (b.front i a α s δ hd h) (b.speed_zero hg ha i (hα.trans hr))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hd' hC.le,mul_le_mul_of_nonneg_left hα hC.le]
  rcases lt_or_gt_of_ne hj with hj|hj
  · rw [delta_higher d j v i.castSucc (by fin_cases i <;> decide) hj,one_mul]
    linarith only [gasSpeed_gap hg a hj,h₁,(abs_le.mp h₂).2,(abs_le.mp h₃).1,hs]
  rw [delta_lower d j v i.castSucc hj,neg_one_mul]
  linarith only [gasSpeed_gap hg a hj,h₁,(abs_le.mp h₂).1,(abs_le.mp h₃).2,hs]

end Glass.MixedGrid12

