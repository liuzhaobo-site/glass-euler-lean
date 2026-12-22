import Next.SlopeBox
import Next.LabelIntegral
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

open Set
namespace Glass.Tilt
variable {A M h : ℝ} {X : Labels}

theorem slopes_exist (hA : 0 < A) (hM : 1 ≤ M) (hh : 0 ≤ h)
    (hsmall : A*(8*M+3)*h ≤ 1/2) (hX : admissible M X)
    (W' : Bool → ℝ → ℝ) (hw : ∀ i, Continuous (W' i))
    (hb : ∀ i x, |W' i x| ≤ M-1)
    (H : Bool → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hc : ∀ i, Continuous (H i)) (hd : ∀ i z, ‖H i z‖ ≤ A) :
    ∃ P : Labels, slopeBox M P ∧
      ∀ i (t : ℝ), t ∈ Icc (-h) h → ∀ x, P i (t,x) = ((1,W' i x) : ℝ × ℝ) +
        ∫ s in (0:ℝ)..t, H i (localArgs X i (s,x)) (tangentArgs X P i (s,x)) := by
  have hm := zero_le_one.trans hM
  let s := {P : Labels | slopeBox M P}
  let U : Bool → ℝ → ℝ × ℝ := fun i x => (1,W' i x)
  let G := fun (P : Labels) (i : Bool) (p : ℝ × ℝ) =>
    H i (localArgs X i p) (tangentArgs X P i p)
  have hne : s.Nonempty := by
    refine ⟨fun _ => BoundedContinuousFunction.const _ (1,0),?_⟩
    intro i p
    change (1:ℝ) ∈ Icc _ _ ∧ |(0:ℝ)| ≤ M
    exact ⟨by norm_num,by simpa using hm⟩
  have hU : ∃ B : ℝ, ∀ i x, ‖U i x‖ ≤ B := by
    refine ⟨M,fun i x => ?_⟩
    simp only [U,Prod.norm_def,norm_one,Real.norm_eq_abs,max_le_iff]
    exact ⟨hM,(hb i x).trans (sub_le_self _ zero_le_one)⟩
  have hgc : ∀ P ∈ s, ∀ i, Continuous (G P i) :=
    fun P hP i => ((hc i).comp (hX.args_cont i)).clm_apply (slopeBox.args_cont hP hX i)
  have hgb : ∀ P ∈ s, ∀ i p, ‖G P i p‖ ≤ A*(3*M) := by
    intro P hP i p
    exact ((H i _).le_opNorm _).trans (mul_le_mul (hd i _) (slopeBox.args_bound hP hM X i p)
      (norm_nonneg _) hA.le)
  have hgl : ∀ P ∈ s, ∀ Q ∈ s, ∀ i p, dist (G P i p) (G Q i p) ≤
      A*(8*M+3)*dist P Q := by
    intro P hP Q hQ i p
    dsimp only [G]
    rw [dist_eq_norm_sub,← map_sub,mul_assoc]
    refine ((H i _).le_opNorm _).trans (mul_le_mul (hd i _) ?_ (norm_nonneg _) hA.le)
    rw [← dist_eq_norm_sub]
    exact slopeBox.args_distance hP hQ X i p
  have hsm : A*(3*M)*h ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show 3*M ≤ 8*M+3 by linarith only [hM]) hA.le) hh).trans hsmall
  have hinv : ∀ P ∈ s, ∀ Q : Labels,
      (∀ i (p : ℝ × ℝ), Q i p = U i p.2 + advance h (G P i) p) → Q ∈ s := by
    intro P hP Q hQ i p
    have hz := (advance_size hh (by positivity) (hgb _ hP i) p).trans hsm
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hz
    rw [hQ]
    simp only [U,Prod.fst_add,Prod.snd_add,mem_Icc]
    obtain ⟨ha,hb'⟩ := abs_le.mp hz.1
    refine ⟨⟨by linarith only [ha],by linarith only [hb']⟩,?_⟩
    exact (abs_add_le _ _).trans (by linarith only [hz.2,hb i p.2])
  obtain ⟨P,hP,hint⟩ := label_integral (slope_closed M) hne U
    (fun i => continuous_const.prodMk (hw i)) hU G hgc
    (by positivity : 0 ≤ A*(3*M)) (by positivity : 0 ≤ A*(8*M+3))
    hh hsmall hgb hgl hinv
  refine ⟨P,hP,fun i t ht x => ?_⟩
  simpa only [U,G,advance,clipTime_eq ht] using hint i (t,x)

end Glass.Tilt
