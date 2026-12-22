import Next.LabelIntegral
import Next.ArgsBounds

open Set
namespace Glass.Tilt
variable {A M h : ℝ}

/-- Characteristic maps at a short time step, with no assumption of
prior trajectory existence or invertibility of the initial-label map. -/
theorem labels_exist (hA : 0 < A) (hM : 1 ≤ M) (hh : 0 ≤ h)
    (hsmall : A*(1+4*M)*h ≤ 1/2)
    (W : Bool → ℝ → ℝ) (hw : ∀ i, Continuous (W i))
    (hb : ∃ B : ℝ, ∀ i x, |W i x| ≤ B)
    (hl : ∀ i x y, |W i x-W i y| ≤ (M-1)*|x-y|)
    (F : Bool → ℝ × ℝ × ℝ → ℝ × ℝ) (hf : ∀ i, Continuous (F i))
    (hb' : ∀ i p, ‖F i p‖ ≤ A)
    (hl' : ∀ i x y, dist (F i x) (F i y) ≤ A*dist x y) :
    ∃ X : Labels, admissible M X ∧
      ∀ i (t : ℝ), t ∈ Icc (-h) h → ∀ x,
      X i (t,x) = ((0,W i x) : ℝ × ℝ) + ∫ s in (0:ℝ)..t, F i (localArgs X i (s,x)) := by
  have hm := zero_le_one.trans hM
  let s := {X : Labels | admissible M X}
  let U : Bool → ℝ → ℝ × ℝ := fun i x => (0,W i x)
  let G (X : Labels) (i : Bool) := F i ∘ localArgs X i
  have hne : s.Nonempty := by
    refine ⟨fun _ => BoundedContinuousFunction.const _ (0,0),?_⟩
    intro i t x y
    change |(0:ℝ)-0| ≤ _ ∧ |(0:ℝ)-0| ≤ _
    simp only [sub_zero,abs_zero]
    exact ⟨by positivity,by positivity⟩
  have hU : ∃ B : ℝ, ∀ i x, ‖U i x‖ ≤ B := by
    obtain ⟨B,hB⟩ := hb
    refine ⟨B,fun i x => ?_⟩
    dsimp only [U]
    rw [Prod.norm_def, norm_zero, Real.norm_eq_abs,max_eq_right (abs_nonneg _)]
    exact hB i x
  have hgc : ∀ X ∈ s, ∀ i, Continuous (G X i) :=
    fun X hX i => (hf i).comp (admissible.args_cont hX i)
  have hgl : ∀ X ∈ s, ∀ Y ∈ s, ∀ i p, dist (G X i p) (G Y i p) ≤
      A*(1+4*M) * dist X Y := by
    intro X hX Y hY i p
    rw [mul_assoc]
    exact (hl' i _ _).trans (mul_le_mul_of_nonneg_left
      (admissible.args_distance hX hY hm i p) hA.le)
  have hsm : A*(3*M)*h ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show 3*M ≤ 1+4*M by linarith only [hM]) hA.le) hh).trans hsmall
  have hinv : ∀ X ∈ s, ∀ Y : Labels,
      (∀ i (p : ℝ × ℝ), Y i p = U i p.2 + advance h (G X i) p) → Y ∈ s := by
    intro X hX Y hY i t x y
    have hbb : ∀ u : ℝ, dist (G X i (u,x)) (G X i (u,y)) ≤ A*(3*M)*|x-y| := by
      intro u
      rw [mul_assoc]
      exact (hl' i _ _).trans (mul_le_mul_of_nonneg_left
        (admissible.args_lip hX hM i u x y) hA.le)
    have hd := advance_dist hh (by positivity : 0 ≤ A*(3*M)*|x-y|)
      (hgc X hX i) (hgc X hX i) t x y hbb
    rw [mul_right_comm (A*(3*M))] at hd
    have hm' := hd.trans (mul_le_mul_of_nonneg_right hsm (abs_nonneg _))
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at hm'
    simp only [hY,U,Prod.fst_add,Prod.snd_add,zero_add]
    refine ⟨hm'.1,?_⟩
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith only [hm'.2,hl i x y,abs_nonneg (x-y)])
  obtain ⟨X,hX,hint⟩ := label_integral (labels_closed M) hne U
    (fun i => continuous_const.prodMk (hw i)) hU G hgc hA.le
    (by positivity : 0 ≤ A*(1+4*M)) hh hsmall (fun X _ i p => hb' i _) hgl hinv
  refine ⟨X,hX,fun i t ht x => ?_⟩
  simpa only [U,G,advance,clipTime_eq ht,Function.comp_apply] using hint i (t,x)

end Glass.Tilt
