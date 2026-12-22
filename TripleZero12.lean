import TwoRoots12
import Mathlib.Analysis.Calculus.ContDiff.Operations
open Set Real Metric
open scoped Topology
noncomputable section
namespace Glass.Interaction12
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem triple_zero_mixed {K : Set X} {F : (ℝ × ℝ) × X → E}
    (hK : IsCompact K) (hf : ContDiff ℝ 3 F)
    (h₀ : ∀ p ∈ K, ∀ y : ℝ, F ((0,y),p) = 0)
    (h₁ : ∀ p ∈ K, ∀ x : ℝ, F ((x,0),p) = 0)
    (hdiag : ∀ p ∈ K, ∀ x : ℝ, F ((x,x),p) = 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K, ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
      ‖F ((x,y),p)‖ ≤ C*|x| * |y| * |y-x| := by
  let Z := (ℝ × ℝ) × X
  let e : Z := ((0,1),0)
  let H (z : Z) := fderiv ℝ F z e
  have hfd : ContDiff ℝ 2 (fderiv ℝ F) := hf.fderiv_right (by decide)
  let ev : (Z →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E e
  have hH : ContDiff ℝ 2 H := ev.contDiff.comp hfd
  have hder (x y : ℝ) (p : X) : HasDerivAt (fun t : ℝ => F ((x,t),p)) (H ((x,y),p)) y := by
    have hline : HasDerivAt (fun t : ℝ => ((x,t),p)) e y :=
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)).prodMk (hasDerivAt_const y p)
    exact (hf.differentiable (by decide) ((x,y),p)).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((x,t),p)) y hline
  have hH₀ (p : X) (hp : p ∈ K) (y : ℝ) : H ((0,y),p) = 0 := by
    have hh := hder 0 y p
    rw [show (fun t : ℝ => F ((0,t),p)) = fun _ => 0 from funext (h₀ p hp)] at hh
    exact hh.unique (hasDerivAt_const y (0:E))
  let B : Set (X × ℝ) := K ×ˢ Icc (-1:ℝ) 1
  have hB : IsCompact B := hK.prod isCompact_Icc
  let J (z : (ℝ × ℝ) × (X × ℝ)) := H ((z.1.1,z.1.2+z.2.2),z.2.1)
  have hJ : ContDiff ℝ 2 J := hH.comp (show ContDiff ℝ 2 (fun z : (ℝ × ℝ) × (X × ℝ) => ((z.1.1,z.1.2+z.2.2),z.2.1)) by fun_prop)
  obtain ⟨r,C,hr,hC,est⟩ := mixed_wave_compact (K := B) hB (F := J) (fun _ _ => hJ.contDiffAt)
  refine ⟨min (r/2) 1,C,by positivity,hC,?_⟩
  intro p hp x y hx hy
  by_cases hx0 : x = 0
  · subst x; simp [h₀ p hp]
  have hx₁ := (le_min_iff.mp hx).1
  have hy₁ := (le_min_iff.mp hy).1
  have hx₂ := (le_min_iff.mp hx).2
  have hxy : |y-x| ≤ r := (abs_sub _ _).trans (by linarith)
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖H ((x,t*y),p)-H ((x,t*x),p)‖ ≤ C*|x| * |y-x| := by
    have ht' : |t*(y-x)| ≤ |y-x| := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    have htx : t*x ∈ Icc (-1:ℝ) 1 := by
      apply abs_le.mp
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hx₂
    have hh := est (p,t*x) ⟨hp,htx⟩ x (t*(y-x)) (hx₁.trans (by linarith)) (ht'.trans hxy)
    dsimp [J] at hh
    rw [show t*(y-x)+t*x = t*y by ring] at hh
    simp only [zero_add,hH₀ p hp,sub_zero,add_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left ht' (by positivity))
  have h := two_roots_bound hx0 (h₁ p hp x) (hdiag p hp x) (fun t => hder x t p) hb
  exact h.trans_eq (by ring)
end Glass.Interaction12
