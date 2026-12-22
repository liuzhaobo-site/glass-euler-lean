import Paper.Sections.MassDifferential
import Paper.Sections.Compatibility
import Paper.Sections.Mixing

/-! §§7.2–7.3. The derivative of a translating blended acoustic family.
Positions, masses and weights may vary simultaneously. -/
noncomputable section
open Filter
open scoped Matrix.Norms.Operator Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ ε t x : ℝ}

/-- A single translating label, for any differentiable generator. -/
theorem translate_column {m X φ : ℝ → ℝ} {R : ℝ → GasMatrix} {u v : ℝ} {D : GasMatrix}
    (hm : HasDerivAt m u t) (hv : HasDerivAt X v t)
    (hφ : DifferentiableAt ℝ φ (x-X t)) (hR : HasDerivAt R D t) :
    ∃ A B : GasMatrix,
      HasDerivAt (fun s => (m s * φ (x-X s)) • R s) A t ∧
      HasDerivAt (fun y => (v * (m t * φ (y-X t))) • R t) B x ∧
      A + B = u • (φ (x-X t) • R t) + (m t * φ (x-X t)) • D := by
  have hs := hφ.hasDerivAt.comp t (hv.const_sub x)
  have hy := hφ.hasDerivAt.comp x ((hasDerivAt_id' x).sub_const (X t))
  refine ⟨_,_,(hm.mul hs).smul hR,((hy.const_mul (m t)).const_mul v).smul_const (R t),?_⟩
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [add_assoc,← add_smul,add_comm,smul_smul]
  congr 2
  ring

variable {ι : Type} [Fintype ι] {p : ℝ → ι → ι → ℝ} {m : ι → ℝ → ℝ}
    {u : ι → ℝ}

/-- The explicit time derivative freezes the masses at time t. -/
theorem blend_chain (hg : 1 < γ) (ε : ℝ)
    (hm : ∀ i, HasDerivAt (m i) (u i) t)
    (hp : ∀ i j, DifferentiableAt ℝ (fun s => p s i j) t) (i : ι) :
    HasDerivAt (fun s => shockField γ ε (blendMass (p s) (fun j => m j s) i))
      ((∑ j, p t i j * u j) •
          deriv (shockField γ ε) (blendMass (p t) (fun j => m j t) i) +
        deriv (fun s => shockField γ ε (blendMass (p s) (fun j => m j t) i)) t) t := by
  have h (j) := (hp i j).hasDerivAt
  have ht := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h j).mul (hm j)
  have hw := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h j).mul_const (m j t)
  have hd := ((shockField_smooth hg ε).differentiable (by simp)
    (blendMass (p t) (fun j => m j t) i)).hasDerivAt
  have hb : deriv (fun s => shockField γ ε (blendMass (p s) (fun j => m j t) i)) t =
      (∑ j, deriv (fun s => p s i j) t * m j t) •
        deriv (shockField γ ε) (blendMass (p t) (fun j => m j t) i) :=
    (hd.scomp_of_eq t hw rfl).deriv
  rw [hb,add_comm,← add_smul,← Finset.sum_add_distrib]
  exact hd.scomp_of_eq t ht rfl

theorem blend_evolution (hg : 1 < γ) (ε : ℝ) {X φ : ι → ℝ → ℝ} {v : ι → ℝ}
    (hm : ∀ i, HasDerivAt (m i) (u i) t)
    (hv : ∀ i, HasDerivAt (X i) (v i) t)
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) (x-X i t))
    (hp : ∀ i j, DifferentiableAt ℝ (fun s => p s i j) t) :
    let R := fun s i => shockField γ ε (blendMass (p s) (fun j => m j s) i)
    let A := fun s => mixR (fun i => m i s * φ i (x-X i s)) (R s)
    let B := fun y => mixPhi (fun i => m i t * φ i (y-X i t)) v (R t)
    DifferentiableAt ℝ A t ∧ DifferentiableAt ℝ B x ∧
      deriv A t + deriv B x =
       (∑ l, u l • blendColumn γ ε (p t) (fun i y => φ i (y-X i t)) (fun i => m i t) l x) +
       ∑ i, (m i t * φ i (x-X i t)) •
          deriv (fun s => shockField γ ε (blendMass (p s) (fun j => m j t) i)) t := by
  intro R A B
  choose D E hd he hsum using fun i =>
    translate_column (hm i) (hv i) (hφ i) (blend_chain hg ε hm hp i)
  have hA : HasDerivAt A (∑ i, D i) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hd i
  have hB : HasDerivAt B (∑ i, E i) x :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => he i
  refine ⟨hA.differentiableAt,hB.differentiableAt,?_⟩
  rw [hA.deriv,hB.deriv,← Finset.sum_add_distrib]
  simp only [hsum,blendColumn,smul_add,Finset.sum_add_distrib,Finset.smul_sum,
    Finset.sum_smul,smul_smul,← add_assoc]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ring

end Glass
