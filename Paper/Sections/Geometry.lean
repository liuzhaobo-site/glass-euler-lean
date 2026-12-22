import Paper.Sections.LayerBudget
import Paper.Sections.AcousticArc

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ContDiff ENNReal
namespace Glass

def intercept (ε L y : ℝ) := (1-ε)*L - L*y
def period (L m : ℝ) := 2*L/m
variable {ε L m : ℝ} {s : ℝ → ℝ}

theorem front_order (hL : 0 < L) (hm : 0 < m)
    (hs : ∀ y ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, |s y - s z| ≤ m/4 * |y-z|) (ε : ℝ) :
    ∀ t ∈ Icc 0 (period L m), StrictAntiOn
      (fun y => intercept ε L y + s y*t) (Icc 0 1) := by
  intro t ht y hy z hz hyz
  have h := hs z hz y hy
  rw [abs_of_pos (sub_pos.mpr hyz)] at h
  have h₁ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h) ht.1
  have h₂ := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ m/4*(z-y) by have := sub_pos.mpr hyz; positivity)
  have hh : m/4*(z-y)*period L m = L*(z-y)/2 := by unfold period; field_simp; ring
  unfold intercept
  linarith [h₁.trans (h₂.trans_eq hh), mul_pos hL (sub_pos.mpr hyz)]

theorem layer_ends (he : ε^2 = 1) (hL : 0 < L) (hm : 0 < m)
    (hs : ∀ y ∈ Icc (0:ℝ) 1, m ≤ ε*s y) (x : ℝ) (hx : x ∈ Ioo 0 L) :
    layer (intercept ε L) s 0 x = (1-ε)/2 ∧
    layer (intercept ε L) s (period L m) x = (1+ε)/2 := by
  have ht : 0 < period L m := by unfold period; positivity
  have hmt : m * period L m = 2*L := mul_div_cancel₀ _ hm.ne'
  have hz {t : ℝ} (hh : ∀ y ∈ Ioo (0:ℝ) 1, intercept ε L y + s y*t ≤ x) :
      layer (intercept ε L) s t x = 0 := by
    unfold layer
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    exact ite_eq_right (not_lt.mpr (hh y hy))
  have ho {t : ℝ} (hh : ∀ y ∈ Ioo (0:ℝ) 1, x < intercept ε L y + s y*t) :
      layer (intercept ε L) s t x = 1 := by
    change (∫ y in Ioo (0:ℝ) 1, front (s y) (intercept ε L y) t x) = 1
    rw [setIntegral_congr_fun measurableSet_Ioo
      (show EqOn (fun y => front (s y) (intercept ε L y) t x) (fun _ => 1) (Ioo (0:ℝ) 1)
        from fun y hy => ite_eq_left (hh y hy))]
    simp
  rcases (sq_eq_one_iff.mp he) with rfl|rfl
  · norm_num
    constructor
    · apply hz
      intro y hy
      unfold intercept
      nlinarith [hy.1,hx.1]
    · apply ho
      intro y hy
      have h := mul_le_mul_of_nonneg_right (hs y (Ioo_subset_Icc_self hy)) ht.le
      unfold intercept
      nlinarith [hy.2,hx.2]
  · norm_num
    constructor
    · apply ho
      intro y hy
      unfold intercept
      nlinarith [hy.2,hx.2]
    · apply hz
      intro y hy
      have h := mul_le_mul_of_nonneg_right (hs y (Ioo_subset_Icc_self hy)) ht.le
      unfold intercept
      nlinarith [hy.1,hx.1]

def turn (ε y : ℝ) := (1-ε)/2 + ε*y

theorem turn_mem (he : ε^2 = 1) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    turn ε y ∈ Icc (0:ℝ) 1 := by
  rcases sq_eq_one_iff.mp he with rfl|rfl
  · simpa [turn] using hy
  · unfold turn
    constructor <;> linarith [hy.1,hy.2]

theorem turn_dist (he : ε^2 = 1) (y z : ℝ) : |turn ε y - turn ε z| = |y-z| := by
  rw [show turn ε y - turn ε z = ε*(y-z) by unfold turn; ring,abs_mul]
  rcases sq_eq_one_iff.mp he with rfl|rfl <;> simp

theorem turn_pair {E Q s : ℝ → ℝ} (ε : ℝ) (he : ContDiff ℝ 1 E) (hq : ContDiff ℝ 1 Q)
    (h : ∀ y, deriv Q y = s y * deriv E y) :
    ContDiff ℝ 1 (E ∘ turn ε) ∧ ContDiff ℝ 1 (Q ∘ turn ε) ∧
    ∀ y ∈ Icc (0:ℝ) 1, deriv (Q ∘ turn ε) y = (s ∘ turn ε) y * deriv (E ∘ turn ε) y := by
  have ht : ContDiff ℝ 1 (turn ε) := by unfold turn; fun_prop
  refine ⟨he.comp ht,hq.comp ht,?_⟩
  intro y _
  rw [deriv_comp y ((hq.differentiable (by decide)) _) ((ht.differentiable (by decide)) _),
      deriv_comp y ((he.differentiable (by decide)) _) ((ht.differentiable (by decide)) _),
      h, Function.comp_apply, mul_assoc]

end Glass
