import Paper.Sections.CompatFlux
import Paper.Sections.RelativeFlux

/-! §9.3. Uniform freezing estimates for the strong defect. The bound on the
generator and speed may be fixed after selecting the matrix neighbourhood. -/
noncomputable section
open Set Metric Filter
open scoped Matrix.Norms.Operator ContDiff Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

def frozenTerm (γ : ℝ) (Z R : GasMatrix) (c : ℝ) : State :=
  fderiv ℝ (fun M => flux γ (stateMatrixInverse γ M) + c • stateMatrixInverse γ M)
    Z (Z * R)

variable {γ : ℝ}

theorem frozenTerm_smooth (hg : 1 < γ) {x : GasMatrix × GasMatrix × ℝ}
    (hh : x.1 0 0 ≠ 0) (hs : x.1 2 2 ≠ 0) :
    ContDiffAt ℝ 1 (fun y : GasMatrix × GasMatrix × ℝ => frozenTerm γ y.1 y.2.1 y.2.2) x := by
  let F := fun (y : GasMatrix × GasMatrix × ℝ) (M : GasMatrix) =>
    flux γ (stateMatrixInverse γ M) + y.2.2 • stateMatrixInverse γ M
  have hu := stateMatrixInverse_smooth γ hh hs
  have hp : Physical γ (stateMatrixInverse γ x.1) := gasState_physical hg _ _ _
  have hf : ContDiffAt ℝ ∞ (flux γ) (stateMatrixInverse γ x.1) :=
    (flux_smooth γ).contDiffAt ((physical_open hg).mem_nhds hp)
  have hU : ContDiffAt ℝ ∞ (fun z : (GasMatrix × GasMatrix × ℝ) × GasMatrix =>
      stateMatrixInverse γ z.2) (x,x.1) := by
    change ContDiffAt ℝ ∞ (stateMatrixInverse γ ∘ Prod.snd) (x,x.1)
    exact hu.comp (x,x.1) contDiffAt_snd
  have hc : ContDiffAt ℝ ∞ (fun z : (GasMatrix × GasMatrix × ℝ) × GasMatrix =>
      z.1.2.2) (x,x.1) := by fun_prop
  have hQ : ContDiffAt ℝ ∞ (flux γ ∘ (fun z : (GasMatrix × GasMatrix × ℝ) × GasMatrix =>
      stateMatrixInverse γ z.2)) (x,x.1) := hf.comp (x,x.1) hU
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (x,x.1) := by
    have h := hQ.add (hc.smul hU)
    exact h
  have hd : ContDiffAt ℝ 1 (fun y => fderiv ℝ (F y) y.1) x :=
    ContDiffAt.fderiv (f := F) (g := Prod.fst) hF contDiffAt_fst (by decide)
  have hm : ContDiffAt ℝ 1 (fun y : GasMatrix × GasMatrix × ℝ => y.1 * y.2.1) x :=
    contDiffAt_fst.mul (contDiffAt_fst.comp x contDiffAt_snd)
  exact hd.clm_apply hm

theorem frozenTerm_lip (hg : 1 < γ) {P : GasMatrix} (hh : P 0 0 ≠ 0) (hs : P 2 2 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ B : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ Z Z' R R' : GasMatrix, ∀ c c' : ℝ, ‖Z-P‖ ≤ r → ‖Z'-P‖ ≤ r →
      ‖R‖ ≤ B → ‖R'‖ ≤ B → |c| ≤ B → |c'| ≤ B →
      ‖frozenTerm γ Z R c - frozenTerm γ Z' R' c'‖ ≤
        C * (‖Z-Z'‖ + ‖R-R'‖ + |c-c'|) := by
  have hc (i j : Fin 3) : ContinuousAt (fun Z : GasMatrix => Z i j) P :=
    (continuous_id.matrix_elem i j).continuousAt
  have hu : ∀ᶠ Z in 𝓝 P, Z 0 0 ≠ 0 ∧ Z 2 2 ≠ 0 :=
    ((hc 0 0).eventually (eventually_ne_nhds hh)).and
      ((hc 2 2).eventually (eventually_ne_nhds hs))
  obtain ⟨r,hr,hK⟩ := nhds_basis_closedBall.mem_iff.mp hu
  refine ⟨r,hr,?_⟩
  intro B
  let K := closedBall P r ×ˢ (closedBall (0:GasMatrix) B ×ˢ closedBall (0:ℝ) B)
  have hk : IsCompact K := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hv : Convex ℝ K := (convex_closedBall _ _).prod
    ((convex_closedBall _ _).prod (convex_closedBall _ _))
  have hd : ContDiffOn ℝ 1 (fun y : GasMatrix × GasMatrix × ℝ =>
      frozenTerm γ y.1 y.2.1 y.2.2) K := by
    intro y hy
    exact (frozenTerm_smooth hg (x := y) (hK hy.1).1 (hK hy.1).2).contDiffWithinAt
  obtain ⟨M,hM⟩ := hd.exists_lipschitzOnWith (by decide) hv hk
  refine ⟨(M:ℝ)+1,by positivity,?_⟩
  intro Z Z' R R' c c' hz hz' hR hR' hc hc'
  have hmem (W A : GasMatrix) (s : ℝ) (hw : ‖W-P‖ ≤ r) (ha : ‖A‖ ≤ B)
      (ht : |s| ≤ B) : (W,A,s) ∈ K := by
    simpa [K,mem_closedBall,dist_eq_norm] using And.intro hw (And.intro ha ht)
  refine (hM.norm_sub_le (hmem Z R c hz hR hc) (hmem Z' R' c' hz' hR' hc')).trans ?_
  apply mul_le_mul (le_add_of_nonneg_right zero_le_one) _ (norm_nonneg _) (by positivity)
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff]
  have hx := norm_nonneg (Z-Z')
  have hy := norm_nonneg (R-R')
  have ht := abs_nonneg (c-c')
  constructor
  · linarith
  constructor <;> linarith

theorem frozenTerm_bound (hg : 1 < γ) {P : GasMatrix} (hh : P 0 0 ≠ 0) (hs : P 2 2 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ B : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ Z R : GasMatrix, ∀ c : ℝ,
      ‖Z-P‖ ≤ r → ‖R‖ ≤ B → |c| ≤ B → ‖frozenTerm γ Z R c‖ ≤ C * ‖R‖ := by
  obtain ⟨r,hr,h⟩ := frozenTerm_lip hg hh hs
  refine ⟨r,hr,fun B => ?_⟩
  obtain ⟨C,hC,hL⟩ := h B
  refine ⟨C,hC,?_⟩
  intro Z R c hz hR hc
  have h0 : ‖(0:GasMatrix)‖ ≤ B := by simpa using (norm_nonneg _).trans hR
  simpa [frozenTerm] using hL Z Z R 0 c c hz hz hR h0 hc hc

end Glass
