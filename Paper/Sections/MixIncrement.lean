import Paper.Sections.BookFields
import Paper.Sections.MixIntegral

/-! §8.4. Variation of the reconstructed coefficient within a fixed partition.
For the two times, only the second mass and the first generator require a bound. -/
open MeasureTheory Set
open scoped Matrix.Norms.Operator NNReal
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem mix_increment {ι : Type*} [Fintype ι] {q p : ι → ℝ → ℝ}
    {R S : ι → GasMatrix} {A B K M d : ℝ}
    (hq : ∀ l, Integrable (q l)) (hp : ∀ l, Integrable (p l)) (hn : ∀ l x, 0 ≤ p l x)
    (hm : ∀ l, (∫ x, p l x) ≤ M) (hδ : ∀ l, (∫ x, |q l x - p l x|) ≤ A*d)
    (hr : ∀ l, ‖R l‖ ≤ K) (hs : ∀ l, ‖R l-S l‖ ≤ B*d) :
    (∫ x, ‖mixR (fun l => q l x) R - mixR (fun l => p l x) S‖) ≤
      Fintype.card ι * (A*K + M*B) * d := by
  let f := fun l x => |q l x - p l x| * ‖R l‖ + p l x * ‖R l-S l‖
  have haq (l) : Integrable (fun x => |q l x - p l x|) := ((hq l).sub (hp l)).abs
  have hi (l) : Integrable (f l) :=
    ((haq l).mul_const _).add ((hp l).mul_const _)
  have hb (l) : (∫ x, f l x) ≤ (A*K + M*B)*d := by
    unfold f
    rw [integral_add ((haq l).mul_const _) ((hp l).mul_const _),
      integral_mul_const,integral_mul_const]
    have ha : 0 ≤ A*d := (integral_nonneg (fun _ => abs_nonneg _)).trans (hδ l)
    have hM : 0 ≤ M := (integral_nonneg (hn l)).trans (hm l)
    exact (add_le_add (mul_le_mul (hδ l) (hr l) (norm_nonneg _) ha)
      (mul_le_mul (hm l) (hs l) (norm_nonneg _) hM)).trans_eq (by ring)
  have hq' : Integrable (fun x => mixR (fun l => q l x) R) :=
    integrable_finsetSum _ fun l _ => (hq l).smul_const _
  have hp' : Integrable (fun x => mixR (fun l => p l x) S) :=
    integrable_finsetSum _ fun l _ => (hp l).smul_const _
  calc
    _ ≤ ∫ x, ∑ l, f l x := by
      apply integral_mono (hq'.sub hp').norm (integrable_finsetSum _ fun l _ => hi l)
      intro x
      change ‖mixR (fun l => q l x) R - mixR (fun l => p l x) S‖ ≤ _
      rw [mixR,mixR,← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [show q l x • R l - p l x • S l =
          (q l x-p l x) • R l + p l x • (R l-S l) by rw [sub_smul,smul_sub]; abel]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (hn l x)]
    _ = ∑ l, ∫ x, f l x := integral_finsetSum _ fun l _ => hi l
    _ ≤ ∑ _l : ι, (A*K + M*B)*d := Finset.sum_le_sum fun l _ => hb l
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

theorem shape_translation_bound {φ : ℝ → ℝ} {C : ℝ≥0}
    (hc : HasCompactSupport φ) (hl : LipschitzWith C φ) (a b : ℝ) :
    (∫ x, |φ (x-a) - φ (x-b)|) ≤ 2*volume.real (tsupport φ)*C*|a-b| := by
  let f := (tsupport φ).indicator (fun _ => (1:ℝ))
  have hmeas := (isClosed_tsupport φ).measurableSet
  have hf : Integrable f :=
    (integrable_indicator_iff hmeas).mpr (integrableOn_const hc.measure_lt_top.ne)
  have hi {g : ℝ → ℝ} (hg : Integrable g) (u : ℝ) : Integrable (fun x => g (x-u)) := by
    simp_rw [sub_eq_add_neg]
    exact (measurePreserving_add_right volume (-u)).integrable_comp_of_integrable hg
  have hφ := hl.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  have hpos (x) : 0 ≤ f x := indicator_nonneg (fun _ _ => zero_le_one) _
  calc
    _ ≤ ∫ x, (f (x-a) + f (x-b)) * ((C:ℝ)*|a-b|) := by
      apply integral_mono ((hi hφ a).sub (hi hφ b)).abs (((hi hf a).add (hi hf b)).mul_const _)
      intro x
      change |φ (x-a) - φ (x-b)| ≤ (f (x-a) + f (x-b)) * _
      have hx := hl.dist_le_mul (x-a) (x-b)
      rw [Real.dist_eq,Real.dist_eq,show x-a-(x-b) = -(a-b) by ring,abs_neg] at hx
      by_cases ha : x-a ∈ tsupport φ
      · exact hx.trans (le_mul_of_one_le_left (by positivity)
          ((show 1 ≤ f (x-a) from (indicator_of_mem ha (fun _ => (1:ℝ))).ge).trans
            (le_add_of_nonneg_right (hpos _))))
      by_cases hb : x-b ∈ tsupport φ
      · exact hx.trans (le_mul_of_one_le_left (by positivity)
          ((show 1 ≤ f (x-b) from (indicator_of_mem hb (fun _ => (1:ℝ))).ge).trans
            (le_add_of_nonneg_left (hpos _))))
      rw [image_eq_zero_of_notMem_tsupport ha,image_eq_zero_of_notMem_tsupport hb,
        sub_zero,abs_zero]
      exact mul_nonneg (add_nonneg (hpos _) (hpos _)) (by positivity)
    _ = _ := by
      rw [integral_mul_const,integral_add (hi hf a) (hi hf b),
        integral_sub_right_eq_self,integral_sub_right_eq_self]
      have he : (∫ x, f x) = volume.real (tsupport φ) := integral_indicator_one hmeas
      rw [he]
      ring

theorem TrialBand.density_increment {ι : Type} {j : SpeedBand} {H s t M L d : ℝ}
    (F : TrialBand ι j H) (l : ι) {C : ℝ≥0} (hφ : LipschitzWith C (F.φ l))
    (ht : t ∈ Icc 0 H) (hs : s ∈ Icc 0 H) (hm : F.m l s ≤ M)
    (hδ : |F.m l t - F.m l s| ≤ L*d) (hX : |F.X l t - F.X l s| ≤ L*d) :
    (∫ x, |F.labelDensity t x l - F.labelDensity s x l|) ≤
      (L + M*(2*volume.real (tsupport (F.φ l))*C)*L)*d := by
  let f := fun u x => F.φ l (x-F.X l u)
  have hp (u) : (∫ x, f u x) = 1 := by
    unfold f
    rw [integral_sub_right_eq_self,F.prob]
  have hi (u) := integrable_of_integral_eq_one (hp u)
  have hai : Integrable (fun x => |f t x - f s x|) := ((hi t).sub (hi s)).abs
  have hM := (F.pos l s hs).trans hm
  let D := 2*volume.real (tsupport (F.φ l))*C
  have hD : 0 ≤ D := by unfold D; positivity
  have hbound : (∫ x, |f t x - f s x|) ≤ D*(L*d) :=
    (shape_translation_bound (F.compact l) hφ _ _).trans (mul_le_mul_of_nonneg_left hX hD)
  calc
    _ ≤ ∫ x, |F.m l t - F.m l s| * f t x + F.m l s * |f t x - f s x| := by
      apply integral_mono (((F.label_spec ht l).2.2.sub (F.label_spec hs l).2.2).abs)
        (((hi t).const_mul _).fun_add (hai.const_mul _))
      intro x
      change |F.m l t * f t x - F.m l s * f s x| ≤ _
      rw [show F.m l t * f t x - F.m l s * f s x =
        (F.m l t - F.m l s) * f t x + F.m l s * (f t x - f s x) by ring]
      apply (abs_add_le _ _).trans_eq
      rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ f t x from F.nonneg l _),
        abs_of_nonneg (F.pos l s hs)]
    _ = |F.m l t - F.m l s| + F.m l s * (∫ x, |f t x - f s x|) := by
      rw [integral_add ((hi t).const_mul _) (hai.const_mul _),
        integral_const_mul,integral_const_mul,hp,mul_one]
    _ ≤ L*d + M*(D*(L*d)) := add_le_add hδ (mul_le_mul hm hbound
      (integral_nonneg fun _ => abs_nonneg _) hM)
    _ = _ := by unfold D; ring

end Glass
