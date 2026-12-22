import AxisRate12
import IdealMerge12
import MergeFraction12
import Paper.Sections.Exponent
open Set Real
open scoped ContDiff
noncomputable section
namespace Glass.Interaction12

def firstGap (γ : ℝ) (p : ℝ × ℝ) := chi γ (-(p.1+p.2))-chi γ (-p.1)/chi γ p.1*chi γ (-p.2)
def secondGap (γ : ℝ) (p : ℝ × ℝ) := chi γ (-p.2)-chi γ (-(p.2+p.1))

private theorem smooth_chi {γ : ℝ} (hg : 1 < γ) : ContDiff ℝ 2 (chi γ) := by
  have h : ContDiff ℝ 2 (fun x : ℝ => alpha γ+(1-alpha γ)*exp x) := by fun_prop
  refine h.sqrt (fun x => ?_)
  rw [← chi_sq hg]
  exact (pow_pos (chi_pos hg x) _).ne'

private theorem chi_pos_jet {γ : ℝ} (hg : 1 < γ) : HasDerivAt (chi γ) ((1-alpha γ)/2) 0 := by
  have hr : alpha γ+(1-alpha γ)*exp (0:ℝ) ≠ 0 := by
    rw [← chi_sq hg]; exact (pow_pos (chi_pos hg 0) _).ne'
  have h := (((hasDerivAt_id' (0:ℝ)).exp.const_mul (1-alpha γ)).const_add (alpha γ)).sqrt hr
  have hrad : alpha γ+(1-alpha γ) = 1 := by ring
  convert h using 1 <;> first | rfl | simp [chi,hrad] | ring

private theorem chi_neg_jet {γ : ℝ} (hg : 1 < γ) :
    HasDerivAt (fun x => chi γ (-x)) (-(1-alpha γ)/2) 0 := by
  convert chi_neg_deriv hg 0 using 1
  simp

private theorem firstGap_smooth {γ : ℝ} (hg : 1 < γ) : ContDiff ℝ 2 (firstGap γ) := by
  let C := smooth_chi hg
  unfold firstGap
  have hC₁ := C.comp (contDiff_fst.neg : ContDiff ℝ 2 (fun p : ℝ × ℝ => -p.1))
  have hC₂ := C.comp (contDiff_snd.neg : ContDiff ℝ 2 (fun p : ℝ × ℝ => -p.2))
  have hC₃ := C.comp (contDiff_fst : ContDiff ℝ 2 (fun p : ℝ × ℝ => p.1))
  have hC₄ := C.comp (show ContDiff ℝ 2 (fun p : ℝ × ℝ => -(p.1+p.2)) by fun_prop)
  exact hC₄.sub ((hC₁.div hC₃ (fun p => (chi_pos hg p.1).ne')).mul hC₂)

private theorem secondGap_smooth {γ : ℝ} (hg : 1 < γ) : ContDiff ℝ 2 (secondGap γ) := by
  unfold secondGap
  exact ((smooth_chi hg).comp (show ContDiff ℝ 2 (fun p : ℝ × ℝ => -p.2) by fun_prop)).sub
    ((smooth_chi hg).comp (show ContDiff ℝ 2 (fun p : ℝ × ℝ => -(p.2+p.1)) by fun_prop))

private theorem gap_jet {F : ℝ × ℝ → ℝ} {k : ℝ} (hf : ContDiff ℝ 2 F)
    (h : HasDerivAt (fun a => F (a,0)) k 0) : fderiv ℝ F (0,0) (1,0) = k := by
  exact (((hf.differentiable (by decide) (0,0)).hasFDerivAt.comp_hasDerivAt (f := fun a : ℝ => (a,0)) 0
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 (0:ℝ)))).unique h)

private theorem firstGap_jet {γ : ℝ} (hg : 1 < γ) : fderiv ℝ (firstGap γ) (0,0) (1,0) = (1-alpha γ)/2 := by
  apply gap_jet (firstGap_smooth hg)
  have hd := (chi_neg_jet hg).sub (((chi_neg_jet hg).div (chi_pos_jet hg) (chi_pos hg 0).ne').mul_const 1)
  convert hd using 1
  · funext x; simp [firstGap]
  · simp

private theorem secondGap_jet {γ : ℝ} (hg : 1 < γ) : fderiv ℝ (secondGap γ) (0,0) (1,0) = (1-alpha γ)/2 := by
  apply gap_jet (secondGap_smooth hg)
  have hd := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (chi_neg_jet hg)
  convert hd using 1
  · funext x; simp [secondGap]
  · ring

/-- The ideal interaction speed fractions satisfy product-order bounds
for the full interval of sufficiently small positive shocks. -/
theorem ideal_merge_quantitative {γ : ℝ} (hg : 1 < γ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a b ξ ζ : ℝ, 0 < a → a ≤ r → 0 < b → b ≤ r →
      (a+b)*|crossingShift (chi γ (-a)) (chi γ (-a)/chi γ a*chi γ (-b)) (chi γ (-(a+b))) ξ ζ| ≤
        a*|ξ|+b*|ζ|+C*a*b*(|ξ|+|ζ|) := by
  let k := (1-alpha γ)/2
  have hk : 0 < k := by dsimp [k]; linarith [(alpha_bounds hg).2]
  obtain ⟨r₁,C₁,hr₁,hC₁,hX⟩ := axis_rate (firstGap_smooth hg).contDiffAt
    (fun b => by simp [firstGap]) (firstGap_jet hg)
  obtain ⟨r₂,C₂,hr₂,hC₂,hY⟩ := axis_rate (secondGap_smooth hg).contDiffAt
    (fun b => by simp [secondGap]) (secondGap_jet hg)
  let D := C₁+C₂
  have hD : 0 < D := by unfold D; positivity
  refine ⟨min (min r₁ r₂) (k/(4*D)),4*D/k,by positivity,by positivity,?_⟩
  intro a b ξ ζ ha ha' hb hb'
  have ha₁ := (le_min_iff.mp (le_min_iff.mp ha').1).1
  have hb₁ := (le_min_iff.mp (le_min_iff.mp hb').1).1
  have ha₂ := (le_min_iff.mp (le_min_iff.mp ha').1).2
  have hb₂ := (le_min_iff.mp (le_min_iff.mp hb').1).2
  have h₁ := hX a b ha.le ha₁ hb.le hb₁
  have h₂ := hY b a hb.le hb₂ ha.le ha₂
  let s := chi γ (-a)
  let v := chi γ (-a)/chi γ a*chi γ (-b)
  let u := chi γ (-(a+b))
  have hx : |(u-v)-k*a| ≤ D*a*(a+b) := by
    change |firstGap γ (a,b)-k*a| ≤ _
    exact h₁.trans (by unfold D; nlinarith [mul_nonneg (mul_nonneg hC₂.le ha.le) (add_nonneg ha.le hb.le)])
  have hy : |(s-u)-k*b| ≤ D*b*(a+b) := by
    change |secondGap γ (b,a)-k*b| ≤ _
    exact h₂.trans (by unfold D; nlinarith [mul_nonneg (mul_nonneg hC₁.le hb.le) (add_nonneg ha.le hb.le)])
  have hsmall : D*(a+b) ≤ k/2 := by
    have ha₃ := (le_div_iff₀ (show 0 < 4*D by positivity)).mp (le_min_iff.mp ha').2
    have hb₃ := (le_div_iff₀ (show 0 < 4*D by positivity)).mp (le_min_iff.mp hb').2
    linarith only [ha₃,hb₃]
  have hgap : k*(a+b)/2 ≤ s-v := by
    have hxa := (abs_le.mp hx).1
    have hya := (abs_le.mp hy).1
    have hh := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ a+b by positivity)
    nlinarith only [hxa,hya,hh]
  obtain ⟨hl,hr⟩ := ideal_merge_order hg ha hb
  exact merge_shift_product ha hb hD.le hk hx hy hgap ⟨hl.le,hr.le⟩
end Glass.Interaction12
