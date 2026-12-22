import Interaction12
open Real
noncomputable section
namespace Glass.Interaction12

/-- Tangent position through one transverse interaction. An outgoing
front of speed u has the stated displacement at a fixed observation time. -/
def crossingShift (s v u ξ ζ : ℝ) : ℝ := ξ+(s-u)*(ζ-ξ)/(s-v)

theorem crossingShift_eq (s v u ξ ζ : ℝ) (h : v < s) :
    crossingShift s v u ξ ζ = ζ+(v-u)*(ζ-ξ)/(s-v) := by
  unfold crossingShift
  field_simp [sub_ne_zero.mpr h.ne']
  ring

theorem crossingShift_bound {s v u ξ ζ K a : ℝ} (hgap : 1/2 ≤ s-v)
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hu : |u-s| ≤ K*a) :
    |crossingShift s v u ξ ζ| ≤ |ξ|+2*K*a*(|ξ|+|ζ|) := by
  have hpos : 0 < s-v := by linarith only [hgap]
  unfold crossingShift
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_div,abs_mul,abs_sub_comm s u,abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  have hξζ := (abs_sub ζ ξ).trans_eq (add_comm _ _)
  have h₁ := mul_le_mul hu hξζ (abs_nonneg _) (mul_nonneg hK ha)
  have h₂ := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2*K*a*(|ξ|+|ζ|))
  nlinarith only [h₁,h₂]

theorem crossingShift_bound_right {s v u ξ ζ K a : ℝ} (hgap : 1/2 ≤ s-v)
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hu : |u-v| ≤ K*a) :
    |crossingShift s v u ξ ζ| ≤ |ζ|+2*K*a*(|ξ|+|ζ|) := by
  rw [crossingShift_eq _ _ _ _ _ (by linarith only [hgap])]
  have hpos : 0 < s-v := by linarith only [hgap]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_div,abs_mul,abs_sub_comm v u,abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  have hξζ := (abs_sub ζ ξ).trans_eq (add_comm _ _)
  have h₁ := mul_le_mul hu hξζ (abs_nonneg _) (mul_nonneg hK ha)
  have h₂ := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2*K*a*(|ξ|+|ζ|))
  nlinarith only [h₁,h₂]

/-- For conserved strengths, speed changes proportional to the crossing
partner produce the weighted tangent error proportional to the product
of strengths. -/
theorem crossing_weight {s v u w ξ ζ K a b : ℝ} (hgap : 1/2 ≤ s-v)
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : |u-s| ≤ K*b) (hw : |w-v| ≤ K*a) :
    a*|crossingShift s v u ξ ζ|+b*|crossingShift s v w ξ ζ| ≤
      a*|ξ|+b*|ζ|+4*K*a*b*(|ξ|+|ζ|) := by
  have h₁ := mul_le_mul_of_nonneg_left (crossingShift_bound (ξ := ξ) (ζ := ζ) hgap hK hb hu) ha
  have h₂ := mul_le_mul_of_nonneg_left (crossingShift_bound_right (ξ := ξ) (ζ := ζ) hgap hK ha hw) hb
  nlinarith only [h₁,h₂]

end Glass.Interaction12

namespace Glass.Interaction12
open Set Metric Real
open scoped ContDiff NNReal

theorem row_speed_smooth {γ : ℝ} (hg : 1 < γ) (i : Fin 3) :
    ContDiff ℝ 1 (fun z : ℝ × (ℝ × ℝ × ℝ) => rowShockSpeed γ i z.1 z.2) := by
  have hχ : ContDiff ℝ ∞ (chi γ) := by
    have h : ContDiff ℝ ∞ (fun b : ℝ => alpha γ + (1 - alpha γ) * exp b) := by fun_prop
    refine h.sqrt (fun b => ?_)
    rw [← chi_sq hg]
    exact (pow_pos (chi_pos hg b) _).ne'
  have hs : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => acousticC γ p.1 p.2.2) := by
    unfold acousticC cOut
    fun_prop
  have hχ' : ContDiff ℝ 1 (fun z : ℝ × (ℝ × ℝ × ℝ) => chi γ (-z.1)) :=
    (hχ.of_le (by decide)).comp (contDiff_fst.neg)
  fin_cases i
  · simp only [rowShockSpeed]
    exact (hs.comp contDiff_snd).mul hχ'.neg
  · simp only [rowShockSpeed]
    exact contDiff_const
  simp only [rowShockSpeed]
  exact (hs.comp ((spaceWave_smooth hg 2).of_le (by decide))).mul hχ'

theorem row_speed_lip {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hk : IsCompact K) :
    ∃ L : ℝ≥0, ∀ i : Fin 3, LipschitzOnWith L
      (fun z : ℝ × (ℝ × ℝ × ℝ) => rowShockSpeed γ i z.1 z.2) (Icc (-1:ℝ) 1 ×ˢ K) := by
  have hh : IsCompact (Icc (-1:ℝ) 1 ×ˢ K) := isCompact_Icc.prod hk
  choose J hJ using fun i : Fin 3 =>
    (row_speed_smooth hg i).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hh
  refine ⟨∑ i,J i,fun i => (hJ i).weaken ?_⟩
  exact Finset.single_le_sum (fun j _ => (show 0 ≤ J j from zero_le)) (Finset.mem_univ i)

end Glass.Interaction12

namespace Glass.Interaction12
open Real Finset

theorem crossingShift_coarse {s v u ξ ζ : ℝ} (hgap : 1/2 ≤ s-v)
    (hs : |s| ≤ 2) (hu : |u| ≤ 2) :
    |crossingShift s v u ξ ζ| ≤ 9*(|ξ|+|ζ|) := by
  have h := crossingShift_bound (u := u) (ξ := ξ) (ζ := ζ) (K := 4) (a := 1) hgap (by norm_num) (by norm_num) (by
    rw [mul_one]
    exact (abs_sub _ _).trans (by linarith only [hs,hu]))
  linarith only [h,abs_nonneg ξ,abs_nonneg ζ]

/-- Changes in strengths and new outgoing waves add an error controlled
by their interaction-product budget. -/
theorem crossing_weight_full {ι : Type*} [Fintype ι]
    {s v u w ξ ζ C K a b A B : ℝ} {q v' : ι → ℝ}
    (hgap : 1/2 ≤ s-v) (hs : |s| ≤ 2) (hu : |u| ≤ 2) (hw : |w| ≤ 2)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : A ≤ a+C*a*b) (hB : B ≤ b+C*a*b)
    (h'u : |u-s| ≤ K*b) (h'w : |w-v| ≤ K*a)
    (hq : ∀ i, 0 ≤ q i) (hv : ∀ i, |v' i| ≤ 2) (hnew : ∑ i,q i ≤ C*a*b) :
    A*|crossingShift s v u ξ ζ|+B*|crossingShift s v w ξ ζ|+
      ∑ i,q i*|crossingShift s v (v' i) ξ ζ| ≤
      a*|ξ|+b*|ζ|+(4*K+27*C)*a*b*(|ξ|+|ζ|) := by
  have h₁ := crossing_weight (ξ := ξ) (ζ := ζ) hgap hK ha hb h'u h'w
  have h₂ := mul_le_mul_of_nonneg_right hA (abs_nonneg (crossingShift s v u ξ ζ))
  have h₃ := mul_le_mul_of_nonneg_right hB (abs_nonneg (crossingShift s v w ξ ζ))
  have h₄ := mul_le_mul_of_nonneg_left (crossingShift_coarse (ξ := ξ) (ζ := ζ) hgap hs hu) (by positivity : 0 ≤ C*a*b)
  have h₅ := mul_le_mul_of_nonneg_left (crossingShift_coarse (ξ := ξ) (ζ := ζ) hgap hs hw) (by positivity : 0 ≤ C*a*b)
  have h₆ : ∑ i,q i*|crossingShift s v (v' i) ξ ζ| ≤ (C*a*b)*(9*(|ξ|+|ζ|)) := by
    calc
      _ ≤ ∑ i,q i*(9*(|ξ|+|ζ|)) := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (crossingShift_coarse (ξ := ξ) (ζ := ζ) hgap hs (hv i)) (hq i)
      _ = (∑ i,q i)*(9*(|ξ|+|ζ|)) := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hnew (by positivity)
  nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆]
end Glass.Interaction12


namespace Glass.Interaction12
open Real

theorem interaction_components {γ C x y : ℝ} {i j : Fin 3} {p : ℝ × ℝ × ℝ}
    {A : WaveEvent.Result} {flag : Bool} (hne : i ≠ j)
    (h : WaveEvent.Solves γ C p (.ordinary i j x y flag) A) :
    |waveComponent i A.1-x| ≤ C*|x| * |y| ∧
    |waveComponent j A.1-y| ≤ C*|x| * |y| ∧
    ∀ k, k ≠ i → k ≠ j → |waveComponent k A.1| ≤ C*|x| * |y| := by
  have hq := h.2.2.1
  change ‖A.1 - (waveSlot i x + waveSlot j y)‖ ≤ C*|x| * |y| at hq
  constructor
  · have he := (waveComponent_error i A.1 (waveSlot i x+waveSlot j y)).trans hq
    simpa [waveComponent_add,waveComponent_slot,hne] using he
  constructor
  · have he := (waveComponent_error j A.1 (waveSlot i x+waveSlot j y)).trans hq
    simpa [waveComponent_add,waveComponent_slot,hne.symm] using he
  intro k hki hkj
  have he := (waveComponent_error k A.1 (waveSlot i x+waveSlot j y)).trans hq
  simpa [waveComponent_add,waveComponent_slot,hki,hkj] using he
end Glass.Interaction12
