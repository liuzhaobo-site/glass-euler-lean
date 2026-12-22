import Next.TraceSpeed

/-! §§7.3,8.4. The time-dependent evaluation with the instantaneous
velocity agrees pointwise with the formula used by the ODE. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H γ c b : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {v : ℝ → EState H N n}

theorem trace_pairs_eq {M : ℝ≥0} (hl : LipschitzOnWith M v (Icc 0 H))
    (hs : AcousticPaths H N n v) (hφ : IsLeafKernel φ) (hw : 0 < meshWidth 0 N)
    (γ : ℝ) (H₀ : ℝ → ℝ) (P : Allocation H N n) (U : Path) (p : Branch c b σ)
    (j : LaunchBatch H N) (y : LaunchWeights N (TrialLabels H N n)) (d : Fin (10*N))
    (t x : ℝ) (h₀ : (v 0).1.1 = leftStart σ p)
    (hU : U t = gasPath γ H₀ φ v t) :
    let Z := leftStart σ p
    let F := withTraceSpeed (assemble γ H₀ hl hs hφ hw P U) γ H₀ φ Z j v
    actualPairs γ H₀ φ c b σ j (pattern H₀ (meshWidth 0 N) Z t) p y t (v t) d x =
      readPairs γ H₀ F t x σ j y d := by
  intro Z F
  let w := meshWidth 0 N
  let Y₀ := meshCenter N
  let S := principalSet H N n
  let Q := pattern H₀ w Z t
  have he : F.U t = sliceProfile γ H₀ φ w Z Y₀ S t (v t) := by
    change U t = _
    rw [hU,gasPath,h₀]
  have hq : sliceQ φ w Y₀ (v t) = bandsQ F.a F.d F.k t := by
    funext i
    rcases i with (l|i)|k <;> rfl
  have h₁ : (fun i => F.a.X i 0) = Z := h₀
  have hf : F.R t = sliceField γ H₀ w Z S t (v t) := by
    change spatialField (ν := Fin (10*N)) γ F.a F.d H₀ w S t = _
    unfold spatialField spatialMass
    rw [h₁]
    rfl
  let A := fun z => stateMatrix γ (sliceProfile γ H₀ φ w Z Y₀ S t (v t) z)
  have hm : meshColumns γ F H₀ S t = sliceColumns γ H₀ φ w Z Y₀ S t (v t) A := by
    unfold meshColumns
    rw [he,h₁]
    rfl
  have hu : (fun l r => cellCorrection γ F.a F.U H₀ N r l t x) =
      slicePayment γ H₀ φ Z Q t (v t) A x := by
    have hu' := payment_eq F.a F.U Z (v t) t x γ H₀ φ h₁ (fun _ => rfl) (fun _ _ => rfl)
    rw [he] at hu'
    exact hu'
  unfold readPairs
  rw [hf,hm,hu,← hq,he]
  rfl

end Glass.LeafTable
