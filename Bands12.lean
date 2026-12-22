import Marker12
import Next.LaxGap
import Next.TrainSpeed

open Real Set Filter
open scoped Topology
namespace Glass.New12

private theorem rise {f : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt f a 0) (ha : 0 < a) (hz : f 0 = 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f s := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually (lt_mem_nhds ha),
    self_mem_nhdsWithin] with s h hs
  simp only [zero_add,hz,sub_zero,smul_eq_mul] at h
  exact pos_of_mul_pos_right h (inv_nonneg.mpr (show 0 < s from hs).le)

/-- Uniform bands for turning the estimates in (5.4) into (5.6).
The two speed errors may have opposite signs. -/
theorem marker_bands {γ : ℝ} (hg : 1 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b : ℝ, 0 < b → b ≤ ε →
      let l := chi γ b - b/32
      let p := chi γ b + b/32
      let q := chi γ (2*b) - b/32
      let U := chi γ (2*b) + b/32
      3/4 < l ∧ l ≤ p ∧ p < q ∧ q ≤ U ∧
      b/16 ≤ q-p ∧ U-l ≤ 2*b ∧ (U-l)*(4/3) < 1/4 := by
  have hc : HasDerivAt (chi γ) ((1-alpha γ)/2) 0 := by
    have hd := (((Real.hasDerivAt_exp 0).const_mul (1-alpha γ)).const_add (alpha γ)).sqrt
      (by simp)
    simpa using! hd
  have h₂ : HasDerivAt (fun x : ℝ => chi γ (2*x)) (((1-alpha γ)/2)*2) 0 := by
    have h : HasDerivAt (chi γ) ((1-alpha γ)/2) (2*(0:ℝ)) := by simpa using hc
    simpa only [mul_one,Function.comp_def] using h.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul 2)
  have h := h₂.sub hc
  have hlo := rise (h.sub ((hasDerivAt_id' (0:ℝ)).div_const 8))
    (by linarith [(alpha_bounds hg).2]) (by norm_num)
  have hhi := rise ((hasDerivAt_id' (0:ℝ)).sub h)
    (by linarith [(alpha_bounds hg).1]) (by norm_num)
  have ha := rise (hc.sub_const 1) (by linarith [(alpha_bounds hg).2]) (by simp)
  obtain ⟨r,hr,H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hlo.and (hhi.and ha))
  refine ⟨min r (1/16),lt_min hr (by norm_num),?_⟩
  intro b hb hbr l p q U
  obtain ⟨h₁,h₂,h₃⟩ := H (show b ∈ Ioc 0 r from ⟨hb,(le_min_iff.mp hbr).1⟩)
  simp only [Pi.sub_apply] at h₁ h₂ h₃
  have hb' := (le_min_iff.mp hbr).2
  unfold l p q U
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- With left endpoint −3, the returning fan remains strictly to the
left of −1/2 until time two, including free segments after events. -/
theorem returning_fan {N : ℕ} {t x v : ℕ → ℝ}
    (ht : MonotoneOn t (Iic N)) (h₀ : t 0 = 0) (hx : x 0 = -3)
    (hs : ∀ k ≤ N, v k ≤ 9/8)
    (he : ∀ k < N, x (k+1) = x k + (t (k+1)-t k)*v k)
    {u : ℝ} (hu : u ∈ Icc (t N) 2) :
    x N + (u-t N)*v N ≤ -(3/4) := by
  have h : (∑ k ∈ Finset.range N, (x (k+1)-x k)) ≤
      ∑ k ∈ Finset.range N, (t (k+1)-t k)*(9/8) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hn := Finset.mem_range.mp hk
    have hd := sub_nonneg.mpr (ht hn.le (Nat.succ_le_of_lt hn) (Nat.le_succ k))
    rw [he k hn, add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (hs k hn.le) hd
  rw [Finset.sum_range_sub,← Finset.sum_mul,Finset.sum_range_sub,h₀,hx] at h
  linarith only [h,hu.2,mul_le_mul_of_nonneg_left (hs N le_rfl) (sub_nonneg.mpr hu.1)]
end Glass.New12

