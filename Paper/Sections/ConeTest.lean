import Paper.Defs.Euler
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Smooth tests of the contracting cone inequality. The spatial weight
is positive exactly in the cone, including arbitrarily close to its sides. -/
noncomputable section
open Real Set Function
open scoped ContDiff
namespace Glass

def coneWeight (a b C : ℝ) (z : ℝ × ℝ) :=
  smoothTransition (z.2 - a - C * z.1) * smoothTransition (b - z.2 - C * z.1)

def coneTest (a b C : ℝ) (θ : ℝ → ℝ) (z : ℝ × ℝ) := θ z.1 * coneWeight a b C z

theorem coneWeight_smooth (a b C : ℝ) : ContDiff ℝ ∞ (coneWeight a b C) := by
  unfold coneWeight
  fun_prop

theorem coneWeight_nonneg (a b C : ℝ) (z : ℝ × ℝ) : 0 ≤ coneWeight a b C z :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem coneWeight_le_one (a b C : ℝ) (z : ℝ × ℝ) : coneWeight a b C z ≤ 1 :=
  (mul_le_of_le_one_right (smoothTransition.nonneg _)
    (smoothTransition.le_one _)).trans (smoothTransition.le_one _)

theorem coneWeight_pos_iff {a b C : ℝ} {z : ℝ × ℝ} :
    0 < coneWeight a b C z ↔ z.2 ∈ Ioo (a + C * z.1) (b - C * z.1) := by
  constructor
  · intro h
    have h₁ : 0 < z.2 - a - C * z.1 := lt_of_not_ge fun hn => by
      simp [coneWeight, smoothTransition.zero_of_nonpos hn] at h
    have h₂ : 0 < b - z.2 - C * z.1 := lt_of_not_ge fun hn => by
      simp [coneWeight, smoothTransition.zero_of_nonpos hn] at h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hr⟩
    exact mul_pos (smoothTransition.pos_of_pos (by linarith))
      (smoothTransition.pos_of_pos (by linarith))

theorem coneWeight_zero_of_outside {a b C : ℝ} {z : ℝ × ℝ}
    (h : z.2 ∉ Ioo (a + C * z.1) (b - C * z.1)) : coneWeight a b C z = 0 :=
  le_antisymm (le_of_not_gt (mt coneWeight_pos_iff.mp h)) (coneWeight_nonneg _ _ _ _)

theorem coneWeight_zero_initial {a b C x : ℝ} (h : x ∉ Ioo a b) :
    coneWeight a b C (0, x) = 0 :=
  coneWeight_zero_of_outside (by simpa using h)

theorem coneTest_nonneg {θ : ℝ → ℝ} (a b C : ℝ) (hn : ∀ t, 0 ≤ θ t)
    (z : ℝ × ℝ) : 0 ≤ coneTest a b C θ z :=
  mul_nonneg (hn _) (coneWeight_nonneg _ _ _ _)

theorem coneTest_valid {a b C L T : ℝ} {θ : ℝ → ℝ}
    (ha : 0 ≤ a) (hb : b ≤ L) (hC : 0 < C)
    (ht : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ Ioo 0 T) :
    IsTest L T (coneTest a b C θ) := by
  let V : Set (ℝ × ℝ) := {z | z.1 ∈ tsupport θ} ∩
    ({z | a + C * z.1 ≤ z.2} ∩ {z | z.2 ≤ b - C * z.1})
  have hV : IsClosed V :=
    ((isClosed_tsupport θ).preimage continuous_fst).inter
      ((isClosed_le (by fun_prop) continuous_snd).inter (isClosed_le continuous_snd (by fun_prop)))
  have hsup : tsupport (coneTest a b C θ) ⊆ V := by
    apply closure_minimal _ hV
    intro z hz
    change θ z.1 * coneWeight a b C z ≠ 0 at hz
    have h := coneWeight_pos_iff.mp
      ((coneWeight_nonneg a b C z).lt_of_ne (right_ne_zero_of_mul hz).symm)
    exact ⟨subset_closure (left_ne_zero_of_mul hz), h.1.le, h.2.le⟩
  have hsub : tsupport (coneTest a b C θ) ⊆ strip L T := by
    intro z hz
    obtain ⟨hθ, hl, hr⟩ := hsup hz
    have htime := hs hθ
    have hp := mul_pos hC htime.1
    change a + C * z.1 ≤ z.2 at hl
    change z.2 ≤ b - C * z.1 at hr
    exact ⟨htime, by linarith, by linarith⟩
  refine ⟨(ht.comp contDiff_fst).mul (coneWeight_smooth a b C), ?_, hsub⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _)
    (hsub.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

private theorem weight_direction {a b C E Q : ℝ} (hQ : |Q| ≤ C * E) (z : ℝ × ℝ) :
    fderiv ℝ (coneWeight a b C) z (E,Q) ≤ 0 := by
  let l : Test := fun w => w.2 - a - C * w.1
  let r : Test := fun w => b - w.2 - C * w.1
  have hfst : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hd (x : ℝ) : HasDerivAt smoothTransition (deriv smoothTransition x) x :=
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) x).hasDerivAt
  have hl := (hd (l z)).comp_hasFDerivAt z
    ((hsnd.sub_const a).sub (hfst.const_mul C))
  have hr := (hd (r z)).comp_hasFDerivAt z
    ((hsnd.const_sub b).sub (hfst.const_mul C))
  change fderiv ℝ ((smoothTransition ∘ l) * (smoothTransition ∘ r)) z (E,Q) ≤ 0
  have hder := (hl.mul hr).fderiv
  change fderiv ℝ ((smoothTransition ∘ l) * (smoothTransition ∘ r)) z = _ at hder
  rw [hder]
  change smoothTransition (l z) * (deriv smoothTransition (r z) * (-Q - C * E)) +
    smoothTransition (r z) * (deriv smoothTransition (l z) * (Q - C * E)) ≤ 0
  obtain ⟨h₁, h₂⟩ := abs_le.mp hQ
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _)
      (mul_nonpos_of_nonneg_of_nonpos smoothTransition.monotone.deriv_nonneg (by linarith)))
    (mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _)
      (mul_nonpos_of_nonneg_of_nonpos smoothTransition.monotone.deriv_nonneg (sub_nonpos.mpr h₂)))

theorem coneTest_bound {a b C E Q : ℝ} {θ : ℝ → ℝ}
    (ht : ContDiff ℝ ∞ θ) (hn : ∀ t, 0 ≤ θ t) (hQ : |Q| ≤ C * E) (z : ℝ × ℝ) :
    E * fderiv ℝ (coneTest a b C θ) z (1,0) + Q * fderiv ℝ (coneTest a b C θ) z (0,1)
      ≤ E * coneWeight a b C z * deriv θ z.1 := by
  have hdir (A : ℝ × ℝ →L[ℝ] ℝ) : E * A (1,0) + Q * A (0,1) = A (E,Q) := by
    rw [← smul_eq_mul, ← smul_eq_mul Q, ← map_smul, ← map_smul, ← map_add]
    simp
  rw [hdir]
  have hθ := (ht.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have hw := ((coneWeight_smooth a b C).differentiable (by simp) z).hasFDerivAt
  change fderiv ℝ ((θ ∘ Prod.fst) * coneWeight a b C) z (E,Q) ≤ _
  rw [(hθ.mul hw).fderiv]
  change θ z.1 * fderiv ℝ (coneWeight a b C) z (E,Q) +
    coneWeight a b C z * fderiv ℝ θ z.1 E ≤ _
  rw [fderiv_eq_smul_deriv, smul_eq_mul]
  exact (add_le_of_nonpos_left
    (mul_nonpos_of_nonneg_of_nonpos (hn _) (weight_direction hQ z))).trans_eq (by ring)

end Glass
