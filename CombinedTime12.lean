import CombinedBound12

/-! Horizontal time estimates. Only the swept interval is charged the
amplitude of both states. The postshock estimate is used on a rectangle
that is entirely behind the front at the earlier time. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace Glass.Green12
open New12 FinishStrip12 ForwardGrid
variable {γ b a c C : ℝ} {n : ℕ} {u : Fin (n+1) → ℝ × ℝ} {Q V S : CellMeans n}
    {q v : Tilt.Plane → ℝ} {U : Path}

theorem cut_antitone (hg : 1 < γ) (b a : ℝ) : Antitone (cutPoint γ b a) := by
  intro s t h
  unfold cutPoint
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub h le_rfl) (chi_pos hg b).le)

private theorem continued_slice (g : MatchedGrid γ b c u Q V S) (H : Finished γ b C Q V S q v)
    {l t : ℝ} (ht : t ∈ Icc 0 (a+12)) (h : cutPoint γ b a t ≤ l) :
    IntegrableOn (field γ q v S (t-a)) (Icc l 1) := by
  have he : ContinuousOn (field γ q v S (t-a)) (Icc l 1) := by
    intro x hx
    have hp := inside g hx.1 hx.2 (after_cut g.gas h) (by linarith [ht.2])
    have hc : ContinuousAt (fun z : ℝ × ℝ => field γ q v S z.1 z.2) (t-a,x) :=
      (H.solution.euler g.gas _ hp).1.1.continuousAt
    exact (hc.comp (f := fun y => (t-a,y))
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  exact he.integrableOn_Icc


private theorem rear_part (g : MatchedGrid γ b c u Q V S) (H : Finished γ b C Q V S q v)
    {s t : ℝ} (hC : 0 < C) (hs : s ∈ Icc 0 (a+12)) (ht : t ∈ Icc 0 (a+12)) (hst : s ≤ t) :
    let I := Icc (max 0 (cutPoint γ b a s)) 1
    let F := fun x => ‖field γ q v S (t-a) x - field γ q v S (s-a) x‖
    Integrable (I.indicator F) volume ∧
    (∫ x, I.indicator F x) ≤ C*b^6*(t-s) := by
  intro I F
  have h₁ : cutPoint γ b a s ≤ max 0 (cutPoint γ b a s) := le_max_right _ _
  have h₂ := (cut_antitone g.gas b a hst).trans h₁
  have hint : IntegrableOn F I := ((continued_slice g H ht h₂).sub (continued_slice g H hs h₁)).norm
  refine ⟨hint.integrable_indicator measurableSet_Icc,?_⟩
  rw [integral_indicator measurableSet_Icc]
  by_cases h : max 0 (cutPoint γ b a s) ≤ 1
  · have he := H.temporal h le_rfl (after_cut g.gas h₁)
      (show s-a ≤ t-a from sub_le_sub hst le_rfl) (by linarith [ht.2])
    rwa [show t-a-(s-a) = t-s by ring] at he
  rw [Icc_eq_empty_of_lt (lt_of_not_ge h),setIntegral_empty]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hst)

private theorem middle_part {s t A B : ℝ} (hg : 1 < γ) (b a : ℝ) (hst : s ≤ t) :
    let I := Ioc (cutPoint γ b a t) (cutPoint γ b a s)
    Integrable (I.indicator (fun _ => A+B)) volume ∧
    (∫ x, I.indicator (fun _ => A+B) x) = (A+B)*chi γ b*(t-s) := by
  have hi : IntegrableOn (fun _ : ℝ => A+B) (Ioc (cutPoint γ b a t) (cutPoint γ b a s)) :=
    integrableOn_const (by simp)
  refine ⟨hi.integrable_indicator measurableSet_Ioc,?_⟩
  rw [integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioc_of_le (cut_antitone hg b a hst)]
  unfold cutPoint
  ring

set_option maxHeartbeats 500000 in
private theorem joined_ordered {A B K s t : ℝ} (g : MatchedGrid γ b c u Q V S)
    (H : Finished γ b C Q V S q v) (ha : 0 ≤ a) (hC : 0 < C) (hA : 0 < A)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hu : Budget 1 (a+8) (reference γ) A U)
    (hv : ∀ p ∈ Tilt.strip 1 1 6 14 (d γ b) (r γ b),
      ‖field γ q v S p.2 p.1 - reference γ‖ ≤ B) (hl : LipBound 1 (a+8) K U)
    (hs : s ∈ Icc 0 (a+12)) (ht : t ∈ Icc 0 (a+12)) (hst : s ≤ t) :
    l1 1 (joined γ b a U q v S t) (joined γ b a U q v S s) ≤
      (K+(A+B)*chi γ b+C*b^6)*(t-s) := by
  let W := joined γ b a U q v S
  let T := min t (a+8)
  let R := min s (a+8)
  let F := fun x => ‖U T x - U R x‖
  let I := Ioc (cutPoint γ b a t) (cutPoint γ b a s)
  let J := Icc (max 0 (cutPoint γ b a s)) 1
  let M := I.indicator (fun _ => A+B)
  let D := J.indicator (fun x => ‖field γ q v S (t-a) x - field γ q v S (s-a) x‖)
  have hR := clip_mem ha hs
  have hT := clip_mem ha ht
  have hi : Integrable F (dx 1) := ((hu.2 T hT).1.sub (hu.2 R hR).1).norm
  have hm : Integrable M volume ∧ (∫ x, M x) = (A+B)*chi γ b*(t-s) :=
    middle_part g.gas b a hst
  have hd : Integrable D volume ∧ (∫ x, D x) ≤ C*b^6*(t-s) :=
    rear_part g H hC hs ht hst
  have hm' (x) : 0 ≤ M x := indicator_nonneg (fun _ _ => add_nonneg hA.le hB) _
  have hd' (x) : 0 ≤ D x := indicator_nonneg (fun _ _ => norm_nonneg _) _
  have him : Integrable M (dx 1) := hm.1.integrableOn
  have hid : Integrable D (dx 1) := hd.1.integrableOn
  have hmid : (∫ x, M x ∂dx 1) ≤ (A+B)*chi γ b*(t-s) :=
    (setIntegral_le_integral hm.1 (Eventually.of_forall hm')).trans_eq hm.2
  have htail : (∫ x, D x ∂dx 1) ≤ C*b^6*(t-s) :=
    (setIntegral_le_integral hd.1 (Eventually.of_forall hd')).trans hd.2
  have hfront : (∫ x, F x ∂dx 1) ≤ K*(t-s) := by
    refine (hl R hR T hT).trans (mul_le_mul_of_nonneg_left ?_ hK)
    unfold T R
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min hst (le_refl (a+8))))]
    rcases le_total s (a+8) with h|h
    · rw [min_eq_left h]
      exact sub_le_sub (min_le_left _ _) le_rfl
    rw [min_eq_right h,min_eq_right (h.trans hst),sub_self]
    exact sub_nonneg.mpr hst
  have hcomp : ∀ᵐ x ∂dx 1, ‖W t x - W s x‖ ≤ F x + M x + D x := by
    filter_upwards [near_ae hA.le (hu.2 R hR),ae_restrict_mem measurableSet_Ioo] with x hx hx'
    unfold W
    rw [joined_cut g.gas g.strength ha U q v S t x hx',
      joined_cut g.gas g.strength ha U q v S s x hx']
    have hf : 0 ≤ F x := norm_nonneg _
    by_cases h : cutPoint γ b a s < x
    · rw [ite_eq_left ((cut_antitone g.gas b a hst).trans_lt h),ite_eq_left h]
      rw [show D x = _ from indicator_of_mem (show x ∈ J from
        ⟨max_le hx'.1.le h.le,hx'.2.le⟩) (fun y => ‖field γ q v S (t-a) y - field γ q v S (s-a) y‖)]
      exact le_add_of_nonneg_left (add_nonneg hf (hm' x))
    rw [ite_eq_right h]
    refine le_trans ?_ (le_add_of_nonneg_right (hd' x))
    by_cases h' : cutPoint γ b a t < x
    · rw [ite_eq_left h']
      refine le_trans ?_ (le_add_of_nonneg_left hf)
      rw [show M x = A+B from indicator_of_mem (show x ∈ I from ⟨h',le_of_not_gt h⟩) (fun _ => A+B)]
      have hv' : ‖field γ q v S (t-a) x - reference γ‖ ≤ B :=
        hv (x,t-a) (inside g le_rfl hx'.2.le (after_cut g.gas h'.le) (by linarith [ht.2]))
      rw [← dist_eq_norm_sub,add_comm A B]
      exact (dist_triangle_right _ _ (reference γ)).trans (by
        rw [dist_eq_norm_sub,dist_eq_norm_sub]
        exact add_le_add hv' hx)
    rw [ite_eq_right h']
    exact le_add_of_nonneg_right (hm' x)
  unfold l1
  refine (integral_mono_of_nonneg (f := fun x => ‖W t x - W s x‖) (Eventually.of_forall fun x => norm_nonneg _)
    ((hi.add him).add hid) hcomp).trans ?_
  rw [integral_add' (hi.add him) hid,integral_add' hi him,add_mul _ _ (t-s),add_mul K _ (t-s)]
  exact add_le_add (add_le_add hfront hmid) htail

theorem joined_lip {A B K : ℝ} (g : MatchedGrid γ b c u Q V S)
    (H : Finished γ b C Q V S q v) (ha : 0 ≤ a) (hC : 0 < C) (hA : 0 < A)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hu : Budget 1 (a+8) (reference γ) A U)
    (hv : ∀ p ∈ Tilt.strip 1 1 6 14 (d γ b) (r γ b),
      ‖field γ q v S p.2 p.1 - reference γ‖ ≤ B) (hl : LipBound 1 (a+8) K U) :
    LipBound 1 (a+12) (K+(A+B)*chi γ b+C*b^6) (joined γ b a U q v S) := by
  intro s hs t ht
  rcases le_total s t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact joined_ordered g H ha hC hA hB hK hu hv hl hs ht h
  rw [l1_swap,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  exact joined_ordered g H ha hC hA hB hK hu hv hl ht hs h

theorem joined_budget {A B K : ℝ} (g : MatchedGrid γ b c u Q V S)
    (H : Finished γ b C Q V S q v) (ha : 0 ≤ a) (hC : 0 < C) (hA : 0 < A)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hu : Budget 1 (a+8) (reference γ) A U)
    (hv : ∀ p ∈ Tilt.strip 1 1 6 14 (d γ b) (r γ b),
      ‖field γ q v S p.2 p.1 - reference γ‖ ≤ B) (hl : LipBound 1 (a+8) K U) :
    Budget 1 (a+12) (reference γ) (4*A+2*B+C*b^6) (joined γ b a U q v S) := by
  have hm (t) (ht : t ∈ Icc 0 (a+12)) := joined_near g H ha hC hA hB hu hv ht
  exact ⟨lip_continuous (fun t ht => (hm t ht).1) (joined_lip g H ha hC hA hB hK hu hv hl),hm⟩

end Glass.Green12
