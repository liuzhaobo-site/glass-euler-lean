import Paper.Sections.SpatialColumn
import Paper.Sections.BlendEvolution

/-! §9.3. The principal d labels differentiate their own shock strength.
For ordinary d labels the generator is constant through zero mass. -/
open Set Filter
open scoped Classical Matrix.Norms.Operator Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H t : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
  {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

private theorem right_diagonal (γ : ℝ) (φ : κ → ℝ → ℝ) (m : κ → ℝ) (i : κ) (x : ℝ) :
    blendColumn γ 1 (fun i j => if i = j then 1 else 0) φ m i x =
      φ i x • shockField γ 1 (m i) +
      (m i * φ i x) • deriv (shockField γ 1) (m i) := by
  simp [blendColumn,blendMass,ite_mul,mul_ite,ite_smul]

theorem right_evolution (hg : 1 < γ) (ht : t ∈ Ioo 0 H)
    (hm : ∀ i, HasDerivAt (F.d.m i) (spaceRate F.P (ld i) t) t)
    (hv : ∀ i, HasDerivAt (F.d.X i) (F.v t (ld i)) t)
    (hφ : ∀ i, Differentiable ℝ (F.d.φ i))
    (hR : ∀ s ∈ Icc 0 H, ∀ i,
      F.R s (ld i) = shockField γ 1 (if i ∈ S then F.d.m i s else 0))
    (H₀ : ℝ → ℝ) (x : ℝ) :
    let A := fun s => mixR (F.d.labelDensity s x) (fun i => F.R s (ld i))
    let B := fun y => mixPhi (F.d.labelDensity t y) (fun i => F.v t (ld i))
      (fun i => F.R t (ld i))
    DifferentiableAt ℝ A t ∧ DifferentiableAt ℝ B x ∧
      deriv A t + deriv B x =
        ∑ i, spaceRate F.P (ld i) t • baseDensity γ F H₀ S t (ld i) x := by
  intro A B
  let D := fun i => if i ∈ S then
    spaceRate F.P (ld i) t • deriv (shockField γ 1) (F.d.m i t) else 0
  have hd (i : κ) : HasDerivAt (fun s => F.R s (ld i)) (D i) t := by
    by_cases hi : i ∈ S
    · simp only [D,hi,ite_true]
      have h := ((shockField_smooth hg 1).differentiable (by simp) (F.d.m i t)).hasDerivAt
      refine (h.scomp t (hm i)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      simp only [hR s hs i,hi,ite_true,Function.comp_apply]
    · simp only [D,hi,ite_false]
      refine (hasDerivAt_const t (shockField γ 1 0)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      simp only [hR s hs i,hi,ite_false]
  choose U V hu hv' he using fun i =>
    translate_column (x := x) (hm i) (hv i) (hφ i _) (hd i)
  have hA : HasDerivAt A (∑ i, U i) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hu i
  have hB : HasDerivAt B (∑ i, V i) x :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hv' i
  refine ⟨hA.differentiableAt,hB.differentiableAt,?_⟩
  rw [hA.deriv,hB.deriv,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => (he i).trans ?_
  rw [hR t (Ioo_subset_Icc_self ht) i]
  by_cases hi : i ∈ S
  · simp only [ld,baseDensity,Sum.elim_inl,Sum.elim_inr,hi,ite_true,D,right_diagonal,
      smul_add]
    rw [smul_comm (F.d.m i t * F.d.φ i (x-F.d.X i t))]
  · simp [ld,baseDensity,hi,D,shockField_zero hg]

end Glass
