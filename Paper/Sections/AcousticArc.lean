import Paper.Sections.Reset
import Paper.Sections.Charts
import Paper.Sections.Characteristics

/-! Acoustic arcs at fixed entropy for the simple waves of §2.2. -/
noncomputable section
open Real
open scoped ContDiff
namespace Glass

def arc (γ ε q v S d y : ℝ) :=
  gasState γ (simpleQ ε q (d*y)) (simpleV γ ε q v S (d*y)) S

def arcSpeed (γ ε q S d y : ℝ) :=
  ε * acousticC γ (simpleQ ε q (d*y)) S

theorem arc_smooth (γ ε q v S d : ℝ) :
    ContDiff ℝ ∞ (arc γ ε q v S d) := by
  let w := fun y => triple (gasTau γ (simpleQ ε q (d*y)) S)
    (simpleV γ ε q v S (d*y)) (exp (simpleQ ε q (d*y)))
  change ContDiff ℝ ∞ (conserved γ ∘ w)
  apply (conserved_smooth γ).comp
  apply (contDiff_piLp _).mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun y => gasTau γ (simpleQ ε q (d*y)) S)
    simp only [gasTau,simpleQ,div_eq_mul_inv]
    fun_prop
  · change ContDiff ℝ ∞ (fun y => simpleV γ ε q v S (d*y))
    simp only [simpleV,gasH,simpleQ,div_eq_mul_inv]
    fun_prop
  · change ContDiff ℝ ∞ (fun y => exp (simpleQ ε q (d*y)))
    unfold simpleQ
    fun_prop

theorem arcSpeed_smooth (γ ε q S d : ℝ) :
    ContDiff ℝ ∞ (arcSpeed γ ε q S d) := by
  unfold arcSpeed acousticC cOut simpleQ
  simp only [div_eq_mul_inv]
  fun_prop

theorem arc_zero (γ ε q v S d : ℝ) : arc γ ε q v S d 0 = gasState γ q v S := by
  simp [arc]

variable {γ ε : ℝ}

theorem arc_physical (hg : 1 < γ) (ε q v S d y : ℝ) :
    Physical γ (arc γ ε q v S d y) := gasState_physical hg _ _ _

theorem arc_entropy (hg : 1 < γ) (ε q v S d y : ℝ) :
    entropy γ (arc γ ε q v S d y) = S := gasState_entropy hg _ _ _

theorem arc_characteristic (hg : 1 < γ) (hε : ε^2 = 1) (q v S d y : ℝ) :
    fderiv ℝ (flux γ) (arc γ ε q v S d y) (deriv (arc γ ε q v S d) y) =
      arcSpeed γ ε q S d y • deriv (arc γ ε q v S d) y := by
  let Q := simpleQ ε q (d*y)
  let V := simpleV γ ε q v S (d*y)
  let w := gasTangent γ Q V S ε (exp Q / acousticC γ Q S) 0
  have h : HasDerivAt (fun r => gasState γ (simpleQ ε q r) (simpleV γ ε q v S r) S)
      w (d*y) := by
    unfold w
    rw [pressure_div_c hg]
    exact gasState_deriv (simpleQ_deriv ε q (d*y)) (simpleV_deriv hg hε q v S (d*y))
      (hasDerivAt_const (d*y) S) γ
  have h' : HasDerivAt (arc γ ε q v S d) (d • w) y := h.scomp y (hasDerivAt_const_mul d)
  have hF : fderiv ℝ (flux γ) (arc γ ε q v S d y) w = arcSpeed γ ε q S d y • w :=
    (acoustic_eigen hg hε Q V S).2
  rw [h'.deriv, map_smul, hF, smul_comm]

private theorem arc_balance (hg : 1 < γ) (hε : ε^2 = 1) (q v S d : ℝ)
    {E Q : State → ℝ} (he : ContDiffOn ℝ ∞ E {u | Physical γ u})
    (hq : ContDiffOn ℝ ∞ Q {u | Physical γ u})
    (hr : ∀ u, Physical γ u → fderiv ℝ Q u = (fderiv ℝ E u).comp (fderiv ℝ (flux γ) u)) :
    ContDiff ℝ 1 (E ∘ arc γ ε q v S d) ∧ ContDiff ℝ 1 (Q ∘ arc γ ε q v S d) ∧
      ∀ y, deriv (Q ∘ arc γ ε q v S d) y =
        arcSpeed γ ε q S d y * deriv (E ∘ arc γ ε q v S d) y := by
  have ha := arc_smooth γ ε q v S d
  have hp := arc_physical hg ε q v S d
  refine ⟨(he.comp_contDiff ha hp).of_le (by decide),
    (hq.comp_contDiff ha hp).of_le (by decide),?_⟩
  intro y
  have hy := (physical_open hg).mem_nhds (show arc γ ε q v S d y ∈ {u | Physical γ u} from hp y)
  have h := (ha.differentiable (by decide) y).hasDerivAt
  have hE := ((he.contDiffAt hy).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt y h
  have hQ := ((hq.contDiffAt hy).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt y h
  rw [hQ.deriv, hE.deriv, hr _ (hp y), ContinuousLinearMap.comp_apply,
    arc_characteristic hg hε, map_smul, smul_eq_mul]

theorem arc_entropy_pair (hg : 1 < γ) (hε : ε^2 = 1) (q v S d : ℝ)
    {E Q : State → ℝ} (hEQ : EntropyPair γ E Q) :
    ContDiff ℝ 1 (E ∘ arc γ ε q v S d) ∧ ContDiff ℝ 1 (Q ∘ arc γ ε q v S d) ∧
      ∀ y, deriv (Q ∘ arc γ ε q v S d) y =
        arcSpeed γ ε q S d y * deriv (E ∘ arc γ ε q v S d) y :=
  arc_balance hg hε q v S d hEQ.1 hEQ.2.1 hEQ.2.2.2

theorem arc_conservation (hg : 1 < γ) (hε : ε^2 = 1) (q v S d : ℝ) (i : Fin 3) :
    ContDiff ℝ 1 (fun y => arc γ ε q v S d y i) ∧
    ContDiff ℝ 1 (fun y => flux γ (arc γ ε q v S d y) i) ∧
      ∀ y, deriv (fun r => flux γ (arc γ ε q v S d r) i) y =
        arcSpeed γ ε q S d y * deriv (fun r => arc γ ε q v S d r i) y := by
  let e := (EuclideanSpace.proj i : State →L[ℝ] ℝ)
  refine arc_balance hg hε q v S d (E := e) (Q := e ∘ flux γ) e.contDiff.contDiffOn
    (e.contDiff.comp_contDiffOn (flux_smooth γ)) ?_
  intro u hu
  rw [e.fderiv]
  exact (e.hasFDerivAt.comp u (flux_diff hu).hasFDerivAt).fderiv

end Glass
