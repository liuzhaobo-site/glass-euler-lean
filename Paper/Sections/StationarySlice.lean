import Paper.Sections.Reconstruction
import Mathlib.Analysis.Calculus.MeanValue

/-! §8, exit slice. Recover the physical coordinates directly from the
stationary matrix equation, without assuming their differentiability. -/
noncomputable section
open Set Real
open scoped Matrix.Norms.Operator Topology
namespace Glass

attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

def stateMatrix (γ : ℝ) (u : State) : GasMatrix :=
  gasMatrix γ (log (pressure γ u)) (u 1) (entropy γ u)

variable {γ : ℝ} {Z : ℝ → GasMatrix} {Q : ℝ → ℝ} {U : Profile}

theorem stationary_derivatives {q v S : ℝ → ℝ} {x : ℝ} (hg : 1 < γ)
    (hz : ∀ᶠ y in 𝓝 x, Z y = gasMatrix γ (q y) (v y) (S y))
    (hd : HasDerivAt Z (Z x * (Q x • gasGenerator γ 0 (-1) 0)) x) :
    HasDerivAt q 0 x ∧ HasDerivAt v 0 x ∧ HasDerivAt S (-Q x) x := by
  have he : HasDerivAt (fun y => gasMatrix γ (q y) (v y) (S y))
      (gasMatrix γ (q x) (v x) (S x) * (Q x • gasGenerator γ 0 (-1) 0)) x := by
    rw [← Filter.EventuallyEq.eq_of_nhds hz]
    exact hd.congr_of_eventuallyEq (Filter.EventuallyEq.symm hz)
  have hentry (i j : Fin 3) : HasDerivAt
      (fun y => gasMatrix γ (q y) (v y) (S y) i j)
      ((gasMatrix γ (q x) (v x) (S x) * (Q x • gasGenerator γ 0 (-1) 0)) i j) x :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp he i) j
  have hw : HasDerivAt (fun y => exp (S y)) (exp (S x) * (-Q x)) x := by
    simpa [gasMatrix,gasGenerator,triGroup,triLie,Matrix.mul_apply,Fin.sum_univ_succ]
      using hentry 2 2
  have hs : HasDerivAt S (-Q x) x := by
    simpa only [log_exp, mul_div_cancel_left₀ _ (exp_pos (S x)).ne'] using
      hw.log (exp_pos _).ne'
  have hv : HasDerivAt (fun y => √γ * v y) 0 x := by
    simpa [gasMatrix,gasGenerator,triGroup,triLie,Matrix.mul_apply,Fin.sum_univ_succ]
      using hentry 0 1
  have hh : HasDerivAt (fun y => gasH γ (q y) (S y))
      (gasH γ (q x) (S x) * (beta γ * (-Q x))) x := by
    simpa [gasMatrix,gasGenerator,triGroup,triLie,Matrix.mul_apply,Fin.sum_univ_succ,
      mul_comm] using hentry 0 0
  have hlog : HasDerivAt (fun y => alpha γ*q y + beta γ*S y) (beta γ * (-Q x)) x := by
    unfold gasH at hh
    simpa only [log_exp, mul_div_cancel_left₀ _ (exp_pos _).ne'] using
      hh.log (exp_pos _).ne'
  refine ⟨?_,?_,hs⟩
  · have ha := (alpha_bounds hg).1.ne'
    simpa only [sub_self,zero_div,Pi.sub_apply,add_sub_cancel_right,mul_div_cancel_left₀ _ ha]
      using (hlog.sub (hs.const_mul (beta γ))).div_const (alpha γ)
  · have hγ := (Real.sqrt_pos.2 (by linarith : 0 < γ)).ne'
    simpa only [zero_div,mul_div_cancel_left₀ _ hγ] using hv.div_const (√γ)

private theorem stationary_const {f : ℝ → ℝ} {x y : ℝ}
    (h : ∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt f 0 r) (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) : f x = f y :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun {t} ht => (h t ht).deriv) hx hy

theorem stationary_slice (hg : 1 < γ)
    (hp : ∀ x ∈ Ioo 0 1, Physical γ (U x))
    (hz : ∀ x ∈ Ioo 0 1, Z x = stateMatrix γ (U x))
    (hd : ∀ x ∈ Ioo 0 1, HasDerivAt Z (Z x * (Q x • gasGenerator γ 0 (-1) 0)) x) :
    ∃ q v : ℝ, ∀ x ∈ Ioo 0 1, U x = gasState γ q v (entropy γ (U x)) ∧
      HasDerivAt (fun y => entropy γ (U y)) (-Q x) x := by
  let q := fun y => log (pressure γ (U y))
  let v := fun y => U y 1
  have h (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) := stationary_derivatives
    (q := q) (v := v) (S := fun y => entropy γ (U y)) hg
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) (fun y hy => hz y hy)) (hd x hx)
  have hm : (1/2:ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  refine ⟨q (1/2), v (1/2), fun x hx => ⟨?_, (h x hx).2.2⟩⟩
  rw [stationary_const (fun t ht => (h t ht).1) hm hx,
    stationary_const (fun t ht => (h t ht).2.1) hm hx]
  exact (gasState_surj hg (hp x hx)).symm

theorem stationary_slice_anchor (hg : 1 < γ)
    (hp : ∀ x ∈ Ioo 0 1, Physical γ (U x))
    (hz : ∀ x ∈ Ioo 0 1, Z x = stateMatrix γ (U x))
    (hd : ∀ x ∈ Ioo 0 1, HasDerivAt Z (Z x * (Q x • gasGenerator γ 0 (-1) 0)) x)
    {S : ℝ → ℝ} {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) (he : entropy γ (U b) = S b)
    (hs : ∀ x ∈ Ioo 0 1, HasDerivAt S (-Q x) x) :
    ∃ q v : ℝ, ∀ x ∈ Ioo 0 1, U x = gasState γ q v (S x) := by
  obtain ⟨q,v,h⟩ := stationary_slice hg hp hz hd
  have hzero (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun y => entropy γ (U y) - S y) 0 x := by
    have hdiff := (h x hx).2.sub (hs x hx)
    rw [sub_self] at hdiff
    exact hdiff
  refine ⟨q,v,fun x hx => ?_⟩
  have heq : entropy γ (U x) = S x := sub_eq_zero.mp
    ((stationary_const hzero hx hb).trans (sub_eq_zero.mpr he))
  exact (h x hx).1.trans (by rw [heq])

end Glass
