import Next.ProjectedProfile

/-! §§7.2–7.3. Spatial coefficients at an arbitrary point of the ODE
domain, before trajectories exist. Z stores the initial left centres. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {L : ℕ} {κ ν : Type}

abbrev SliceState (L : ℕ) (κ ν : Type) := State (Fin L) κ ν

def centreAt (Y : ν → ℝ) (v : SliceState L κ ν) : Labels (Fin L) κ ν → ℝ :=
  Sum.elim (Sum.elim v.1.1 v.1.2) Y

def widthAt (w : ℝ) : Labels (Fin L) κ ν → ℝ :=
  Sum.elim (fun _ => w^5) (fun _ => 2*w)

def sliceQ (φ : ℝ → ℝ) (w : ℝ) (Y : ν → ℝ) (v : SliceState L κ ν)
    (i : Labels (Fin L) κ ν) (x : ℝ) :=
  max (v.2.1 i) 0 * leafShape φ (widthAt w i) (x - centreAt Y v i)

def sliceMass (H₀ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (S : Finset κ)
    (t : ℝ) (v : SliceState L κ ν) : Labels (Fin L) κ ν → ℝ :=
  Sum.elim (Sum.elim
    (blendMass (groupWeight H₀ w Z t) (fun l => max (v.2.1 (la l)) 0))
    (fun i => if i ∈ S then max (v.2.1 (ld i)) 0 else 0)) (fun _ => 0)

def sliceField (γ : ℝ) (H₀ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (S : Finset κ)
    (t : ℝ) (v : SliceState L κ ν) (i : Labels (Fin L) κ ν) : GasMatrix :=
  let m := sliceMass H₀ w Z S t v i
  Sum.elim (Sum.elim (fun _ => shockField γ (-1) m) (fun _ => shockField γ 1 m))
    (fun _ => gasGenerator γ 0 (-1) 0) i

variable [Fintype κ] [Fintype ν]

def sliceR (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ)
    (t : ℝ) (v : SliceState L κ ν) (x : ℝ) :=
  mixR (fun i => sliceQ φ w Y v i x) (sliceField γ H₀ w Z S t v)

theorem assembled_sliceR {γ H : ℝ} {H₀ φ : ℝ → ℝ} {N n : ℕ} {K : ℝ≥0}
    {v : ℝ → EState H N n} (hl : LipschitzOnWith K v (Icc 0 H)) (hs : AcousticPaths H N n v)
    (hφ : IsLeafKernel φ) (hw : 0 < meshWidth 0 N) (P : Allocation H N n) (U : Path) (t : ℝ) :
    let F := assemble γ H₀ hl hs hφ hw P U
    sliceR γ H₀ φ (meshWidth 0 N) (v 0).1.1 (meshCenter N) (principalSet H N n) t (v t) =
      spatialR γ F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n) t := by
  intro F
  funext x
  unfold sliceR spatialR
  apply congrArg₂ mixR
  · funext i
    rcases i with (l|j)|r <;> rfl
  · rfl

variable {w : ℝ} {φ : ℝ → ℝ}

omit [Fintype κ] [Fintype ν] in
theorem widthAt_pos (hw : 0 < w) (i : Labels (Fin L) κ ν) : 0 < widthAt w i := by
  rcases i with j|r
  · exact pow_pos hw _
  · exact mul_pos two_pos hw

theorem sliceQ_spec (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Y : ν → ℝ) (v : SliceState L κ ν) (i : Labels (Fin L) κ ν) :
    Continuous (sliceQ φ w Y v i) ∧ (∀ x, 0 ≤ sliceQ φ w Y v i x) ∧
    Integrable (sliceQ φ w Y v i) ∧ (∫ x, sliceQ φ w Y v i x) = max (v.2.1 i) 0 := by
  obtain ⟨h,h',_,hi,he⟩ := leafShape_translate hφ (widthAt_pos hw i) (centreAt Y v i)
  refine ⟨continuous_const.mul h.continuous,fun x => mul_nonneg (le_max_right _ _) (h' x),
    hi.const_mul _,?_⟩
  unfold sliceQ
  rw [integral_const_mul,he,mul_one]

end Glass.LeafTable

