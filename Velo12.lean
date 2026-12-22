import Rear12
import Next.SlabSound
noncomputable section
namespace Glass.Walk12.Chain
open New12 Initial12 Interaction12 Evolution12 StartRow12
variable {γ δ : ℝ} {K : Set Point} {a : SlabData}

theorem velocity_jump (hg : 1 < γ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {δ b r : ℝ} {K : Set Point} {a : SlabData},
    RowOK γ δ K a → ∀ j : Fin a.m, orientation (a.f j) = -1 →
    0 ≤ b → b ≤ 1/8 → 0 ≤ r → r ≤ b/8 →
    |size (a.f j) - b| ≤ 2*r →
    2*shockCoeff γ*(size (a.f j))^3 ≤ 2*r → ‖a.p (j.val+1)-base γ‖ ≤ r →
    |(a.p j.val).2.1 - b| ≤ 3*r+A*b^2 := by
  obtain ⟨C,hC,H⟩ := SliceFront.channels hg
  refine ⟨4*C,by positivity,?_⟩
  intro δ b r K a h j hj hb hb' hr hr' hm hcub ha
  have hsize := (abs_le.mp hm).2
  have hs : size (a.f j) ≤ 2*b := by linarith only [hsize,hr',hb]
  have hq := (jump_data h j hj).2.1
  have hu : |(a.p (j.val+1)).2.1| ≤ r := by
    let z := a.p (j.val+1)-base γ
    simpa [z,base] using (norm_fst_le z.2).trans ((norm_snd_le z).trans ha)
  have hq' : |(a.p j.val).1| ≤ 2*b := by
    have hp : |(a.p (j.val+1)).1| ≤ r := by
      simpa [base] using (norm_fst_le _).trans ha
    rw [hq]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (sizes _).1]; linarith only [hp,hsize,hr',hb])
  have hS : |(a.p j.val).2.2 - entropy γ (reference γ)| ≤ 2*b := by
    have e := (rear_bounds hg h j hj hm (by linarith only [hs,hb']) ha j.val
      (by simp : ‖a.p j.val - a.p j.val‖ ≤ 0)).2
    have hh : |(a.p j.val).2.2 - entropy γ (reference γ)| ≤ r + 2*shockCoeff γ*(size (a.f j))^3 :=
      by simpa using e
    exact hh.trans (by linarith only [hr',hb,hcub])
  have hk : (a.f j).Small γ (2*b) ∧ (a.f j).left = 0 ∧
      |(a.f j).right| = size (a.f j) ∧ (a.f j).extra = 0 := by
    have hw := (h j).1
    have hf := (jump_data h j hj).1
    cases he : a.f j with
    | auxiliary e => simp [he,family] at hf
    | wave p i d =>
      rw [he] at hw hf hs
      have hi : i = 2 := by fin_cases i <;> simp [family] at hf ⊢
      subst i
      have heq : p = a.p j.val := hw.1
      subst p
      simp [SliceFront.Small,SliceFront.left,SliceFront.right,SliceFront.extra,size,
        SliceFront.physicalMass,hq',hS] at hs ⊢
      exact hs
  have hc := (H (by positivity : 0 ≤ 2*b) (by linarith only [hb']) _ hk.1).2
  rw [SliceFront.OnRow.deltaState_eq (h j).1,SliceFront.cost,hk.2.1,hk.2.2.1,hk.2.2.2] at hc
  simp only [Prod.fst_sub,Prod.snd_sub,abs_zero,zero_add,mul_zero,add_zero] at hc
  have hcost := hc.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  apply abs_le.mpr
  constructor <;> linarith only [hq,(abs_le.mp hu).1,(abs_le.mp hu).2,
    (abs_le.mp hm).1,hsize,(abs_le.mp hcost).1,(abs_le.mp hcost).2]
def velC (γ : ℝ) := if hg : 1 < γ then Classical.choose (velocity_jump hg) else 0

end Glass.Walk12.Chain
