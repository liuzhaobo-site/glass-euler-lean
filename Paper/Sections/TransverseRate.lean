import Paper.Sections.BookMotion
import Paper.Sections.SpeedCorrection

/-! §9.3. Identify the two transverse families in the logarithmic
speed correction. Its pointwise density bound holds at every mass. -/
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {γ H t B : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {p : State} {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
    {R : ℝ → Labels ι κ ν → GasMatrix}

theorem acoustic_weight_nonneg_mass (hg : 1 < γ) {x : ℝ} (hx : 0 ≤ x) :
    acousticWeight γ x ∈ Icc (1/2:ℝ) 1 := by
  rcases hx.eq_or_lt with h | h
  · subst x
    exact (acoustic_weight hg (V := 0) (by norm_num) (by norm_num)).1
  have hj : Differentiable ℝ (jump γ) := fun t => (jump_deriv hg t).differentiableAt
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (jump γ) h hj.continuous.continuousOn
    hj.differentiableOn
  rw [jump_zero,sub_zero,sub_zero] at he
  have he' : shockFieldS γ (-1) x = deriv (jump γ) z := by
    rw [he,eq_div_iff h.ne',mul_comm,fieldS_mul,neg_neg,one_mul]
  have hu : deriv (jump γ) z ≤ 1 := by
    rw [(jump_deriv hg z).deriv]
    exact sub_le_self _ (by positivity)
  rw [acousticWeight,he']
  constructor
  · linarith [alpha_add_beta hg,mul_le_mul_of_nonneg_left hu (beta_pos hg).le]
  · linarith [(alpha_bounds hg).1,mul_pos (beta_pos hg) (jump_deriv_pos hg hz.1.ne')]

theorem BookMotion.transverse_sum (hm : BookMotion a d k γ p U A v m R)
    (hg : 1 < γ) (ht : t ∈ Icc 0 H) (f : Labels ι κ ν → ℝ) :
    (∑ e ∈ transverseLabels γ (R t), f e) = (∑ i, f (ld i)) + ∑ r, f (lk r) := by
  have hc (ε z : ℝ) : columnQ γ (shockField γ ε z) = -ε := columnQ_eq hg rfl
  have hl (l) : ¬columnQ γ (R t (la l)) ≤ 0 := by
    rw [(hm.left t ht l).2,hc]
    norm_num
  have hd (i) : columnQ γ (R t (ld i)) ≤ 0 := by
    rw [(hm.right t ht i).2,hc]
    norm_num
  have hk (r) : columnQ γ (R t (lk r)) ≤ 0 := by
    rw [(hm.fixed t ht r).1,show columnQ γ (gasGenerator γ 0 (-1) 0) = 0 from columnQ_eq hg rfl]
  simp only [la,ld,lk] at hl hd hk ⊢
  simp only [transverseLabels,Finset.sum_filter,Fintype.sum_sum_type,hl,hd,hk,
    ite_false,ite_true,Finset.sum_const_zero,zero_add]

theorem BookMotion.transverse_rate (hm : BookMotion a d k γ p U A v m R)
    (hg : 1 < γ) (ht : t ∈ Icc 0 H) (x : ℝ) :
    |∑ e ∈ transverseLabels γ (R t), bandsQ a d k t e x * soundRate γ (R t e)| ≤
      bandDensity d.X d.m d.φ t x + bandDensity k.X k.m k.φ t x := by
  have hb (e : Labels ι κ ν) : |soundRate γ (R t e)| ≤ 1 := by
    have hh (σ z : ℝ) (hs : σ = 1 ∨ σ = -1) (hz : 0 ≤ z) :
        |soundRate γ (shockField γ (-σ) z)| ≤ 1 := by
      obtain ⟨hl,hu⟩ := acoustic_weight_nonneg_mass hg hz
      rw [sound_acoustic hg,abs_mul,abs_of_nonneg (by linarith : 0 ≤ acousticWeight γ z)]
      rcases hs with rfl | rfl <;> simpa using hu
    rcases e with (l|i)|r
    · change |soundRate γ (R t (la l))| ≤ 1
      rw [(hm.left t ht l).2]
      exact hh 1 _ (Or.inl rfl) (hm.left t ht l).1.1
    · change |soundRate γ (R t (ld i))| ≤ 1
      rw [(hm.right t ht i).2]
      simpa using hh (-1) _ (Or.inr rfl) (hm.right t ht i).1.1
    change |soundRate γ (R t (lk r))| ≤ 1
    exact sound_bound hg (V := 0) (by norm_num) (Or.inl (hm.fixed t ht r).1)
  have he : (∑ e ∈ transverseLabels γ (R t), bandsQ a d k t e x) =
      bandDensity d.X d.m d.φ t x + bandDensity k.X k.m k.φ t x :=
    hm.transverse_sum hg ht (fun e => bandsQ a d k t e x)
  rw [← he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  have hn := (bandsQ_spec a d k ht e).2.1 x
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (hb e)

theorem TrialBand.mix_norm {j : SpeedBand} (G : TrialBand ι j H)
    {T : ι → GasMatrix} (ht : t ∈ Icc 0 H) (hT : ∀ i, ‖T i‖ ≤ B) (x : ℝ) :
    ‖mixR (G.labelDensity t x) T‖ ≤ B * bandDensity G.X G.m G.φ t x := by
  unfold bandDensity
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hn := (G.label_spec ht i).2.1 x
  rw [norm_smul,Real.norm_of_nonneg hn,mul_comm]
  exact mul_le_mul_of_nonneg_right (hT i) hn

theorem transverse_matrix (a : TrialBand ι .a H) (d : TrialBand κ .d H)
    (k : TrialBand ν .k H) {T : Labels ι κ ν → GasMatrix}
    (ht : t ∈ Icc 0 H) (hT : ∀ e, ‖T e‖ ≤ B) (x : ℝ) :
    ‖mixR (fun e => bandsQ a d k t e x) T - mixR (a.labelDensity t x) (fun l => T (la l))‖ ≤
      B * (bandDensity d.X d.m d.φ t x + bandDensity k.X k.m k.φ t x) := by
  have he : mixR (fun e => bandsQ a d k t e x) T =
      mixR (a.labelDensity t x) (fun l => T (la l)) +
      (mixR (d.labelDensity t x) (fun i => T (ld i)) +
        mixR (k.labelDensity t x) (fun r => T (lk r))) := by
    unfold mixR
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,add_assoc]
    rfl
  rw [he,add_sub_cancel_left,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (d.mix_norm ht (fun i => hT (ld i)) x)
    (k.mix_norm ht (fun r => hT (lk r)) x))

end Glass
