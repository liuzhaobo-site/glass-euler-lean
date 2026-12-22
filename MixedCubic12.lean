import AxisZero12
import Mathlib.Analysis.Calculus.ContDiff.Operations
open Set Real Metric Filter
open scoped NNReal Topology
noncomputable section
namespace Glass.Interaction12
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mixed_cubic {F : ℝ × ℝ → E} (hf : ContDiffAt ℝ 3 F (0,0))
    (hjet : fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ F p (0,1)-fderiv ℝ F (0,p.2) (0,1)) (0,0) (1,0) = 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ r → 0 ≤ b → b ≤ r →
      ‖F (a,b)-F (a,0)-F (0,b)+F (0,0)‖ ≤ C*a*b*(a+b) := by
  let e : ℝ × ℝ := (0,1)
  let H (p : ℝ × ℝ) := fderiv ℝ F p e-fderiv ℝ F (0,p.2) e
  have hfd : ContDiffAt ℝ 2 (fderiv ℝ F) (0,0) := hf.fderiv_right (by decide)
  let ev : ((ℝ × ℝ) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E e
  have he : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => ((0:ℝ),p.2)) (0,0) := by fun_prop
  have hH : ContDiffAt ℝ 2 H (0,0) := by
    have h₁ := ev.contDiff.contDiffAt.comp (0,0) hfd
    have h₂ := ev.contDiff.contDiffAt.comp (0,0) (hfd.comp (0,0) he)
    exact h₁.sub h₂
  obtain ⟨r,C,hr,hC,bound⟩ := axis_zero hH (fun y => sub_self _) hjet
  have hdiff : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), ContDiffAt ℝ 3 F z := hf.eventually (by decide)
  obtain ⟨d,hd,hd'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hdiff
  refine ⟨min d r,C,lt_min hd hr,hC,?_⟩
  intro a b ha ha' hb hb'
  have had := (le_min_iff.mp ha').1
  have har := (le_min_iff.mp ha').2
  have hbd := (le_min_iff.mp hb').1
  have hbr := (le_min_iff.mp hb').2
  let G (t : ℝ) := F (a,t)-F (0,t)
  have hder (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivWithinAt G (H (a,t)) (Icc 0 b) t := by
    have aux (x : ℝ) (hx : x ∈ Icc 0 d) : HasDerivAt (fun t : ℝ => F (x,t)) (fderiv ℝ F (x,t) e) t := by
      have hh : (x,t) ∈ closedBall (0,0) d := by
        rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_nonneg hx.1,abs_of_nonneg ht.1]
        exact max_le hx.2 (ht.2.trans hbd)
      have hf' : ContDiffAt ℝ 3 F (x,t) := hd' hh
      exact (hf'.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
    exact ((aux a ⟨ha,had⟩).sub (aux 0 ⟨le_rfl,hd.le⟩)).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Icc 0 b) : ‖H (a,t)‖ ≤ C*a*(a+b) :=
    (bound a t ha har ht.1 (ht.2.trans hbr)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right ht.2 a) (by positivity))
  have hg := (convex_Icc (0:ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩
  have heq : F (a,b)-F (a,0)-F (0,b)+F (0,0) = G b-G 0 := by unfold G; abel
  rw [heq]
  simpa [Real.norm_eq_abs,abs_of_nonneg hb,mul_assoc,mul_comm,mul_left_comm] using hg
end Glass.Interaction12
