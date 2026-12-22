import Paper.Sections.ReverseTarget
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The entropy at the reverse endpoint is an antiderivative of the negative
density. Its total variation on the whole line equals the mass of that density. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace Glass

def entropyPrimitive (S₀ : ℝ) (Q : ℝ → ℝ) (x : ℝ) :=
  S₀ - ∫ t in (0:ℝ)..x, Q t

variable (S₀ : ℝ) {Q : ℝ → ℝ}

@[simp] theorem entropyPrimitive_zero (Q : ℝ → ℝ) : entropyPrimitive S₀ Q 0 = S₀ := by
  simp [entropyPrimitive]

theorem entropyPrimitive_deriv (hc : Continuous Q) (x : ℝ) :
    HasDerivAt (entropyPrimitive S₀ Q) (-Q x) x :=
  (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_sub S₀

theorem entropyPrimitive_diff (hc : Continuous Q) (x y : ℝ) :
    entropyPrimitive S₀ Q x - entropyPrimitive S₀ Q y = ∫ t in x..y, Q t := by
  rw [entropyPrimitive, entropyPrimitive, sub_sub_sub_cancel_left]
  exact intervalIntegral.integral_interval_sub_left
    (hc.intervalIntegrable 0 y) (hc.intervalIntegrable 0 x)

theorem entropyPrimitive_antitone (hc : Continuous Q) (hn : ∀ t, 0 ≤ Q t) :
    Antitone (entropyPrimitive S₀ Q) := by
  intro x y hxy
  rw [← sub_nonneg, entropyPrimitive_diff S₀ hc]
  exact intervalIntegral.integral_nonneg_of_forall hxy hn

theorem entropyPrimitive_variation (hc : Continuous Q) (hn : ∀ t, 0 ≤ Q t)
    (hs : Function.support Q ⊆ Ioo (-(1:ℝ)/4) (5/4)) :
    eVariationOn (entropyPrimitive S₀ Q) univ = ENNReal.ofReal (∫ t : ℝ, Q t) := by
  have hanti := entropyPrimitive_antitone S₀ hc hn
  have hcomp : HasCompactSupport Q :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hs.trans Ioo_subset_Icc_self)
  apply le_antisymm
  · have he : eVariationOn (entropyPrimitive S₀ Q) univ =
        eVariationOn (fun x => -entropyPrimitive S₀ Q x) univ := by
      simp only [eVariationOn, edist_neg_neg]
    have hmono : MonotoneOn (fun x => -entropyPrimitive S₀ Q x) univ :=
      fun _ _ _ _ hxy => neg_le_neg (hanti hxy)
    rw [he, eVariationOn.eq_biSup_inter_Icc]
    simp only [mem_ofPred_eq, iSup_le_iff, and_imp, Prod.forall]
    intro a b ha hb hab
    rw [hmono.eVariationOn_eq ha hb, neg_sub_neg, entropyPrimitive_diff S₀ hc,
      intervalIntegral.integral_of_le hab]
    exact ENNReal.ofReal_le_ofReal
      (setIntegral_le_integral (hc.integrable_of_hasCompactSupport hcomp) (ae_of_all _ hn))
  · have hab : -(1:ℝ)/4 ≤ 5/4 := by norm_num
    have hl := eVariationOn.edist_le (entropyPrimitive S₀ Q) (mem_univ (-(1:ℝ)/4))
      (mem_univ (5/4))
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hanti hab)),
      entropyPrimitive_diff S₀ hc, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => not_ne_iff.mp fun h => hx (hs h))] at hl
    exact hl

theorem entropy_primitive {M : ℝ} (hc : ContDiff ℝ ∞ Q) (hn : ∀ t, 0 ≤ Q t)
    (hs : Function.support Q ⊆ Ioo (-(1:ℝ)/4) (5/4)) (hm : (∫ t : ℝ, Q t) ≤ M) :
    ContDiff ℝ ∞ (entropyPrimitive S₀ Q) ∧ Antitone (entropyPrimitive S₀ Q) ∧
    (∀ x ≤ -(1:ℝ)/4, entropyPrimitive S₀ Q x = entropyPrimitive S₀ Q (-(1:ℝ)/4)) ∧
    (∀ x ≥ (5:ℝ)/4, entropyPrimitive S₀ Q x = entropyPrimitive S₀ Q (5/4)) ∧
    (∀ x, -deriv (entropyPrimitive S₀ Q) x = Q x) ∧
    eVariationOn (entropyPrimitive S₀ Q) univ ≤ ENNReal.ofReal M := by
  have hd := entropyPrimitive_deriv S₀ hc.continuous
  refine ⟨?_,entropyPrimitive_antitone S₀ hc.continuous hn,?_,?_,?_,?_⟩
  · have he : deriv (entropyPrimitive S₀ Q) = fun x => -Q x :=
      funext fun x => (hd x).deriv
    exact contDiff_infty_iff_deriv.mpr
      ⟨fun x => (hd x).differentiableAt, by rw [he]; exact hc.neg⟩
  · intro x hx
    have he : EqOn Q (fun _ => 0) (uIcc x (-(1:ℝ)/4)) := by
      rw [uIcc_of_le hx]
      exact fun _ ht => not_ne_iff.mp fun h => (hs h).1.not_ge ht.2
    rw [← sub_eq_zero, entropyPrimitive_diff S₀ hc.continuous, intervalIntegral.integral_congr he]
    simp
  · intro x hx
    have he : EqOn Q (fun _ => 0) (uIcc x ((5:ℝ)/4)) := by
      rw [uIcc_of_ge hx]
      exact fun _ ht => not_ne_iff.mp fun h => (hs h).2.not_ge ht.1
    rw [← sub_eq_zero, entropyPrimitive_diff S₀ hc.continuous, intervalIntegral.integral_congr he]
    simp
  · intro x
    rw [(hd x).deriv, neg_neg]
  · rw [entropyPrimitive_variation S₀ hc.continuous hn hs]
    exact ENNReal.ofReal_le_ofReal hm

theorem reverseEndpoint_of_primitive {k : ℕ} {γ C c b q v : ℝ} {w : Weights k c b}
    {f : Profile} (hc : ContDiff ℝ ∞ Q) (hn : ∀ t, 0 ≤ Q t)
    (hs : Function.support Q ⊆ Ioo (-(1:ℝ)/4) (5/4))
    (hm : (∫ t : ℝ, Q t) ≤ C*b^6)
    (hw : ∀ i : Fin (10*k), ∀ x ∈ meshCell 0 k i.val, x ∈ Ioo 0 1 →
      w.val i / meshWidth 0 k ≤ Q x)
    (hf : SliceEq 1 f (fun x => gasState γ q v (entropyPrimitive S₀ Q x))) :
    ReverseEndpoint γ C b w f := by
  obtain ⟨hc',ha,hl,hr,hd,hv⟩ := entropy_primitive S₀ hc hn hs hm
  refine ⟨q,v,entropyPrimitive S₀ Q,hc',ha,hl,hr,hv,?_,hf⟩
  intro i x hx hx'
  rw [hd]
  exact hw i x hx hx'

end Glass
