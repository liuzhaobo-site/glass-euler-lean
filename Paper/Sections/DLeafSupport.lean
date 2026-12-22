import Paper.Sections.FieldEvolution
import Paper.Sections.TransportEstimate

/-! §9.3. Principal d envelopes and spatial restrictions of strip tests. -/
noncomputable section
open MeasureTheory Set Real
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem UnitTest.space_lip {L H : ℝ} {ψ : Test} (hp : UnitTest L H ψ)
    (t x y : ℝ) : |ψ (t,x) - ψ (t,y)| ≤ |x-y| := by
  have h := (convex_univ : Convex ℝ (univ : Set (ℝ × ℝ))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hp.1.1.differentiable one_ne_zero z) (fun z _ => hp.2.2 z)
    (mem_univ (t,y)) (mem_univ (t,x))
  simpa [Prod.norm_def,Real.norm_eq_abs] using h

theorem UnitTest.restrict_interval {L H a b t : ℝ} {ψ : Test} (hp : UnitTest L H ψ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hab : a ≤ b)
    {g : ℝ → E} (hψ : ∀ x, ψ (t,x) = 0 → g x = 0) (hg : ∀ x ∉ Ioo a b, g x = 0) :
    (∫ x in Ioo 0 L, g x) = ∫ x in a..b, g x := by
  have h (x) (hx : x ∉ Ioo 0 L) : g x = 0 := by
    apply hψ
    by_contra he
    exact hx (hp.1.2.2 (subset_tsupport ψ he)).2
  rw [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo,
    setIntegral_eq_integral_of_forall_compl_eq_zero h,
    setIntegral_eq_integral_of_forall_compl_eq_zero hg]

variable {κ ν : Type} {H t x B : ℝ} {H₀ φ : ℝ → ℝ} {L N n : ℕ}
    {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

theorem MeshGaps.d_exclusion (hg : MeshGaps F H₀ S)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (ht : t ∈ Icc 0 H)
    (hk : IsLeafKernel φ) (hf : ∀ l, F.d.φ l = leafShape φ ((meshWidth 0 N)^5))
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → meshWidth 0 N / 2 ≤ |F.d.X i t - F.d.X j t|)
    {i : κ} (hi : i ∈ S)
    (hx : x ∈ Icc (F.d.X i t - (meshWidth 0 N)^5) (F.d.X i t + (meshWidth 0 N)^5))
    {j : κ} (hne : j ≠ i) : F.d.labelDensity t x j = 0 := by
  let w := meshWidth 0 N
  have hw' : 0 < w := hw.1
  have hsmall : w^5 ≤ w*(1/16)^4 := by
    rw [show w^5 = w*w^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw'.le hw.2 4) hw'.le
  change x ∈ Icc (F.d.X i t - w^5) (F.d.X i t + w^5) at hx
  by_contra hn
  have hnear : |x - F.d.X j t| < w^5 := by
    by_contra! h
    exact hn (by rw [TrialBand.labelDensity,hf,leafShape_zero hk (pow_pos hw' 5) h,mul_zero])
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hnear
  by_cases hj : j ∈ S
  · have hs : w/2 ≤ |F.d.X j t-F.d.X i t| := hsep j hj i hi hne
    rcases le_total (F.d.X i t) (F.d.X j t) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hs
      linarith only [hw',hsmall,h₁,hx.2,hs]
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hs
    linarith only [hw',hsmall,h₂,hx.1,hs]
  have hm := lt_of_le_of_ne (F.d.pos j t ht) (Ne.symm (left_ne_zero_of_mul hn))
  have hs : (w-w^5)/2 ≤ |F.d.X j t - (F.d.X i t - w^5)| := hg.launch t ht j hj hm i hi
  have h : |F.d.X j t - (F.d.X i t - w^5)| ≤ 3*w^5 := by
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hx.1,hx.2,pow_pos hw' 5]
  linarith only [hw',hsmall,hs,h]

variable [Fintype κ] [Fintype ν]

theorem d_leaf_field (ht : t ∈ Icc 0 H) (hB : ∀ e, ‖F.R t e‖ ≤ B)
    {i : κ} (hout : ∀ j, j ≠ i → F.d.labelDensity t x j = 0) :
    ‖runR F t x - F.d.labelDensity t x i • F.R t (ld i)‖ ≤ B *
      (bandDensity F.a.X F.a.m F.a.φ t x + bandDensity F.k.X F.k.m F.k.φ t x) := by
  have hf {ι : Type} [Fintype ι] {f : SpeedBand} (G : TrialBand ι f H)
      (z : ι → Labels (Fin L) κ ν) :
      ‖∑ j, G.labelDensity t x j • F.R t (z j)‖ ≤ B*bandDensity G.X G.m G.φ t x := by
    unfold bandDensity
    rw [Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul,Real.norm_of_nonneg (G.density_pos ht x j),mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _) (G.density_pos ht x j)
  have he : (∑ j, F.d.labelDensity t x j • F.R t (ld j)) =
      F.d.labelDensity t x i • F.R t (ld i) := by
    refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
    rw [hout j hj,zero_smul]
  unfold runR mixR
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change ‖(∑ j, F.a.labelDensity t x j • F.R t (la j)) +
    (∑ j, F.d.labelDensity t x j • F.R t (ld j)) +
    (∑ j, F.k.labelDensity t x j • F.R t (lk j)) - _‖ ≤ _
  rw [he,add_right_comm,add_sub_cancel_right,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (hf F.a la) (hf F.k lk))

end Glass
