import Paper.Sections.SpatialTrial
import Paper.Sections.TriColumn

/-! §7.3. The derivative of the prescribed mean has exactly the three
free Lie coordinates. This is a range statement, independent of estimates
on the integrability or size of the flux. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

/-- The integral of a Lie-algebra-valued field is Lie-algebra-valued.
Use the identity conjugation in the integrated column formula. -/
private theorem negative_mean_tri (D : ℝ → GasMatrix)
    (hd : ∀ x, ∃ r v s, D x = triLie r v s) :
    ∃ r v s, -(∫ x in (0:ℝ)..1, D x) = triLie r v s := by
  let F := (Ioc (0:ℝ) 1).indicator D
  have hf (x : ℝ) : ∃ r v s, F x = triLie r v s := by
    by_cases hx : x ∈ Ioc (0:ℝ) 1
    · simpa only [F,indicator_of_mem hx] using hd x
    · rw [show F x = 0 from indicator_of_notMem hx D]
      exact ⟨0,0,0,by simpa using (tri_scale 0 0 0 0)⟩
  have h := tri_column (Z := fun _ => 1)
    (fun _ => ⟨1,0,1,one_ne_zero,one_ne_zero,triGroup_identity.symm⟩) hf
  simp only [one_mul,inv_one,mul_one] at h
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_indicator measurableSet_Ioc]
  change ∃ r v s, -(∫ x, F x) = triLie r v s
  rw [h,← neg_one_smul ℝ]
  exact ⟨_,_,_,tri_scale _ _ _ _⟩

theorem mean_tangent {ι : Type*} [Fintype ι] (γ : ℝ) (U : Profile)
    (q : ι → ℝ → ℝ) (c : ι → ℝ) (R : ι → GasMatrix)
    (hr : ∀ i, ∃ r v s, R i = triLie r v s) :
    ∃ r v s, -(∫ x in (0:ℝ)..1,
      stateMatrix γ (U x) * mixPhi (fun i => q i x) c R) = triLie r v s := by
  apply negative_mean_tri
  intro x
  have he (i) : R i = triLie (R i 0 0) (R i 0 1) (R i 2 2) := by
    obtain ⟨_,_,_,h⟩ := hr i
    rw [h]
    rfl
  let A := mixPhi (fun i => q i x) c R
  have ha : A = triLie (A 0 0) (A 0 1) (A 2 2) :=
    weighted_tri (fun i => c i * q i x) R he
  obtain ⟨a,b,d,_,_,hu⟩ := state_tri γ (U x)
  change ∃ r v s, stateMatrix γ (U x) * A = triLie r v s
  rw [hu,ha]
  refine ⟨a * A 0 0,a * A 0 1,d * A 2 2,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triGroup,triLie,Matrix.mul_apply,Fin.sum_univ_succ]

variable {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν] {H : ℝ}
    {a : TrialBand (Fin L) .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {γ w : ℝ} {H₀ : ℝ → ℝ} {S : Finset κ}

theorem spatial_mean_tangent (γ : ℝ) (U : Profile)
    (a : TrialBand (Fin L) .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (H₀ : ℝ → ℝ) (w : ℝ) (S : Finset κ) (t : ℝ) :
    ∃ r v s, -(∫ x in (0:ℝ)..1,
      stateMatrix γ (U x) * spatialPhi γ a d k H₀ w S t x) = triLie r v s := by
  refine mean_tangent γ U (bandsQ a d k t) (spatialSpeed a d k t)
    (spatialField γ a d H₀ w S t) ?_
  rintro ((i|i)|i) <;> exact ⟨_,_,_,rfl⟩

theorem SpatialMean.tangent {p : State} {A : ℝ → GasMatrix} {U : Path}
    (hm : SpatialMean γ p a d k H₀ w S A U) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∃ r v s, deriv A t = triLie r v s := by
  filter_upwards [hm.2.2] with t ht
  rw [ht]
  exact spatial_mean_tangent γ (U t) a d k H₀ w S t

end Glass
