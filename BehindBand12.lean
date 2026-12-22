import Shock12
import Next.JumpDrop

noncomputable section
open Finset
namespace Glass.Walk12.Chain
open New12 Initial12 Interaction12 Evolution12 Refine12 StartRow12

variable {γ δ ε C X D : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}

theorem small_jump (hg : 1 < γ) {s : ℝ} (hs : 0 ≤ s) (hl : s ≤ 1/2) :
    |jump γ s| ≤ 2*shockCoeff γ*s^3 := by
  have hn : 0 ≤ jump γ s := by simpa using (jump_strictMono hg).monotone hs
  rw [abs_of_nonneg hn]
  have h := jump_drop hg hl ({0} : Finset ℕ) (fun _ => s) (fun _ _ => hs)
    (by simp) (le_refl 0) hs
  simpa [max_eq_left hs,pow_succ,mul_assoc] using h

theorem shock_entropy {b : SlabData} (h : RowOK γ δ K b)
    (j : Fin b.m) (hj : orientation (b.f j) = -1) :
    (b.p j.val).2.2 = (b.p (j.val+1)).2.2 + jump γ (size (b.f j)) := by
  have ha := (h j).1
  have hf := (jump_data h j hj).1
  cases he : b.f j with
  | auxiliary e => simp [he,family] at hf
  | wave a i d =>
    rw [he] at ha hj hf
    have hi : i = 2 := by fin_cases i <;> simp [family] at hf ⊢
    subst i
    have hd : d < 0 := by
      by_contra! hn
      norm_num [orientation,family,shock,hn] at hj
    simp [ha.2.1,spaceWave,size,SliceFront.physicalMass,SliceFront.extra,
      abs_of_neg hd,max_eq_left (neg_pos.mpr hd).le]

theorem strip_norm {b : SlabData} (H : Box γ D ε K) (h : RowOK γ δ K b)
    (j : Fin b.m) (i : ℕ) (hi : i ≤ j.val)
    (P : Fin b.m → Prop) [DecidablePred P] (hP : ∀ k, i ≤ k.val → k.val < j.val → P k) :
    ‖b.p i-b.p j.val‖ ≤ (D+1) * (∑ k with P k, size (b.f k)) := by
  let p (l : ℕ) := b.p (max i (min l j.val))
  have he : (∑ l : Fin b.m, (p (l.val+1)-p l.val)) = b.p j.val - b.p i := by
    rw [Fin.sum_univ_eq_sum_range (fun l => p (l+1)-p l),sum_range_sub]
    simp [p,max_eq_right hi]
  rw [norm_sub_rev,← he,sum_filter,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  have hD := H.lip.1
  by_cases hl : i ≤ k.val ∧ k.val < j.val
  · rw [ite_eq_left (hP k hl.1 hl.2)]
    simp only [p,min_eq_left (show k.val+1 ≤ j.val from hl.2),min_eq_left hl.2.le,
      max_eq_right hl.1,max_eq_right (show i ≤ k.val+1 by omega)]
    have ha := (h k).1
    cases e : b.f k with
    | auxiliary z =>
      rw [e] at ha
      rw [ha.2.2.1,size,SliceFront.physicalMass,SliceFront.extra,zero_add]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    | wave z u d =>
      rw [e] at ha
      rw [ha.2.1,size,SliceFront.physicalMass,SliceFront.extra,add_zero]
      exact (H.lip.2 u _ ha.2.2.1 d ha.2.2.2.2.1).trans
        (mul_le_mul_of_nonneg_right (lt_add_one D).le (abs_nonneg d))
  have hz : max i (min (k.val+1) j.val) = max i (min k.val j.val) := by omega
  simp only [p,hz,sub_self,norm_zero]
  exact mul_nonneg (by positivity) (by split; exact (h k).2.2.2.le; exact le_rfl)

theorem rear_bounds {a : SlabData} (hg : 1 < γ) (h : RowOK γ δ K a)
    {b r u : ℝ} (j : Fin a.m) (hj : orientation (a.f j) = -1)
    (hs : |size (a.f j) - b| ≤ 2*r) (hl : size (a.f j) ≤ 1/2)
    (ha : ‖a.p (j.val+1) - base γ‖ ≤ r) (i : ℕ) (hi : ‖a.p i - a.p j.val‖ ≤ u) :
    |(a.p i).1 - b| ≤ u + 3*r ∧
    |(a.p i).2.2 - entropy γ (reference γ)| ≤ u + r + 2*shockCoeff γ*(size (a.f j))^3 := by
  have h₁ : |(a.p i).1 - (a.p j.val).1| ≤ u := (norm_fst_le (a.p i-a.p j.val)).trans hi
  have h₂ : |(a.p i).2.2 - (a.p j.val).2.2| ≤ u :=
    (norm_snd_le (a.p i-a.p j.val).2).trans ((norm_snd_le _).trans hi)
  let z := a.p (j.val+1) - base γ
  have h₃ : |(a.p (j.val+1)).1| ≤ r := by
    simpa [z,base] using (norm_fst_le z).trans ha
  have h₄ : |(a.p (j.val+1)).2.2 - entropy γ (reference γ)| ≤ r :=
    (norm_snd_le z.2).trans ((norm_snd_le z).trans ha)
  have h₅ := small_jump hg (h j).2.2.2.le hl
  constructor
  · refine (abs_sub_le _ (a.p j.val).1 _).trans (add_le_add h₁ ?_)
    rw [(jump_data h j hj).2.1,add_sub_assoc]
    exact (abs_add_le _ _).trans ((add_le_add h₃ hs).trans_eq (by ring))
  rw [add_assoc]
  refine (abs_sub_le _ (a.p j.val).2.2 _).trans (add_le_add h₂ ?_)
  rw [shock_entropy h j hj,add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add h₄ h₅)
end Glass.Walk12.Chain

