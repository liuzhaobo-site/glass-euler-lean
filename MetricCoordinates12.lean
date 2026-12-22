import ActualMetric12
import VelocityCoeff12
import SignedFanExist12
import RowGasBilip12

/-! A single choice of the signed connecting fan throughout each
small neighbourhood. Existence and comparability use the actual
inverse estimates. -/
noncomputable section
open Set Real Metric
namespace Glass.MixedGrid12
open Interaction12

structure Coordinates (γ ρ r D M : ℝ) (K : Set Triple) where
  get : Triple → Triple → Triple
  scale : 0 < D
  factor : 0 ≤ M
  zero : ∀ p, get p p = 0
  connect : ∀ p, good γ ρ K p → ∀ y, good γ ρ K y →
    signedFan γ p (get p y) = y ∧ ‖get p y‖ ≤ r
  equiv : ∀ p, good γ ρ K p → ∀ y, good γ ρ K y →
    let Z := D * ∑ i, |entry (get p y) i|
    ‖rowGas γ p-rowGas γ y‖ ≤ Z ∧ Z ≤ M * ‖rowGas γ p-rowGas γ y‖

theorem entry_metric (q : Triple) : ‖q‖ ≤ ∑ i, |entry q i| ∧
    (∑ i, |entry q i|) ≤ 3*‖q‖ := by
  constructor
  · rw [Prod.norm_def,Prod.norm_def,Fin.sum_univ_three]
    refine max_le ?_ (max_le ?_ ?_)
    all_goals simp [entry,Real.norm_eq_abs] <;> linarith [abs_nonneg q.1,abs_nonneg q.2.1,abs_nonneg q.2.2]
  rw [Fin.sum_univ_three]
  linarith only [entry_le q 0,entry_le q 1,entry_le q 2]

theorem coordinates {γ r : ℝ} (hg : 1 < γ) {K : Set Triple} (hK : IsCompact K)
    (hr : 0 < r) :
    ∃ ρ D M : ℝ, 0 < ρ ∧ ρ ≤ r ∧ Nonempty (Coordinates γ ρ r D M K) := by
  classical
  let Z := insert (equilibrium γ) K
  have hZ : IsCompact Z := hK.insert _
  obtain ⟨δ,L,hd,hL,hI⟩ := signed_fan_inverse hg hZ
  obtain ⟨C,hC,hG⟩ := rowGas_bilip hg hZ
  let R := Z ×ˢ closedBall (0:Triple) 1
  have hR : IsCompact R := hZ.prod (isCompact_closedBall _ _)
  have hf : ContDiff ℝ 1 (Function.uncurry (signedFan γ)) := (signedFan_reg hg).of_le (by decide)
  obtain ⟨J,hJ⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hR
  let ρ := min r (min (δ/2) (min r 1 / (2*L)))
  let D := C*((J:ℝ)+1)
  have hD : 0 < D := by unfold D; positivity
  have hchoose (p y : Triple) : ∃ q : Triple,
      (p = y → q = 0) ∧ (good γ ρ K p → good γ ρ K y →
        signedFan γ p q = y ∧ ‖q‖ ≤ min r 1 ∧ ‖q‖ ≤ L*‖y-p‖) := by
    by_cases h : good γ ρ K p ∧ good γ ρ K y
    · have hs : ‖y-p‖ ≤ 2*ρ := by
        have hh := norm_sub_le (y-equilibrium γ) (p-equilibrium γ)
        rw [sub_sub_sub_cancel_right] at hh
        linarith only [hh,h.1.2,h.2.2]
      have hρ : ρ ≤ δ/2 := (min_le_right r _).trans (min_le_left _ _)
      have ht : ‖y-p‖ ≤ δ := by linarith only [hs,hρ]
      obtain ⟨q,hq,hb⟩ := hI p h.1.1 0 y (by simpa using hd.le) ht
      simp only [sub_zero,show signedFan γ p 0 = p by simp [signedFan,signedWave_zero]] at hb
      have hw : ρ ≤ min r 1/(2*L) := (min_le_right _ _).trans (min_le_right _ _)
      have hm : ‖q‖ ≤ min r 1 := by
        linarith only [hb,mul_le_mul_of_nonneg_left hs hL.le,(le_div_iff₀ (by positivity)).mp hw]
      refine ⟨q,?_,fun _ _ => ⟨hq,hm,hb⟩⟩
      rintro rfl
      simpa using hb
    exact ⟨0,fun _ => rfl,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose get hq using hchoose
  refine ⟨ρ,D,D*(3*(L*C)),by unfold ρ; positivity,min_le_left _ _,⟨⟨get,hD,by positivity,
    fun p => (hq p p).1 rfl,?_,?_⟩⟩⟩
  · intro p hp y hy
    obtain ⟨he,hm,_⟩ := (hq p y).2 hp hy
    exact ⟨he,hm.trans (min_le_left _ _)⟩
  intro p hp y hy
  obtain ⟨he,hm,hb⟩ := (hq p y).2 hp hy
  obtain ⟨hc,hc'⟩ := hG p hp.1 y hy.1
  obtain ⟨h₁,h₂⟩ := entry_metric (get p y)
  have hu : (p,get p y) ∈ R := ⟨hp.1,mem_closedBall_zero_iff.mpr (hm.trans (min_le_right _ _))⟩
  have hv : (p,(0:Triple)) ∈ R := ⟨hp.1,by simp⟩
  have hj := hJ.norm_sub_le hu hv
  change ‖signedFan γ p (get p y)-signedFan γ p 0‖ ≤ _ at hj
  rw [he,show signedFan γ p 0 = p by simp [signedFan,signedWave_zero],Prod.norm_def ((p,get p y)-(p,(0:Triple)))] at hj
  simp only [Prod.fst_sub,Prod.snd_sub,sub_self,sub_zero,norm_zero,max_eq_right (norm_nonneg _)] at hj
  rw [norm_sub_rev y p] at hb hj
  constructor
  · refine hc.trans ?_
    change C*‖p-y‖ ≤ C*((J:ℝ)+1)*_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hj.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      h₁ (norm_nonneg _) (by positivity))) hC.le
  rw [mul_assoc D,mul_assoc 3,mul_assoc L]
  exact mul_le_mul_of_nonneg_left
    (h₂.trans (mul_le_mul_of_nonneg_left (hb.trans
      (mul_le_mul_of_nonneg_left hc' hL.le)) (by norm_num))) hD.le

end Glass.MixedGrid12

