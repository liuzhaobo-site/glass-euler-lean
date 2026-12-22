import Next.CellSource

/-! §7.2. Read the true mean equation from the integrated flux block. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

variable {B : CellField c b σ}

theorem Solves.cell_flux (h : Solves γ H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ B)) u)
    (hH : 0 < H) (hφ : IsLeafKernel φ)
    (hs : ∀ p, StrictVelocities H N n (actualRate hw.1
      (sampled H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ B))) p (u p)))
    (p : Branch c b σ) :
    let F := h.read hφ hs (orbitBook hH H₀ hw B u)
      (fun z => extendedPath hH.le (gasPath γ H₀ φ (u z))) p
    ∀ᵐ t ∂volume.restrict (Icc 0 H),
      (actualRate hw.1 (sampled H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ B))) p (u p) t).2.2 =
      -(∫ x in (0:ℝ)..1, stateMatrix γ (F.U t x) *
        spatialPhi γ F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n) t x) := by
  intro F
  have ha : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ i,
      HasDerivAt (F.a.X i) (F.v t (la i)) t :=
    ae_all_iff.mpr (fun i => bandSpeed_deriv F.a F.d F.k (la i))
  have hd : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ i,
      HasDerivAt (F.d.X i) (F.v t (ld i)) t :=
    ae_all_iff.mpr (fun i => bandSpeed_deriv F.a F.d F.k (ld i))
  have hoo : ∀ᵐ t ∂volume.restrict (Icc 0 H), t ∈ Ioo (0:ℝ) H := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hoo,h.derivatives p,ha,hd,bandSpeed_ae F.a F.d F.k] with t ht hder hal hdr hv
  let w := meshWidth 0 N
  let Z := leftStart σ p
  let Y₀ := meshCenter N
  let S := principalSet H N n
  let Q := pattern H₀ w Z t
  let T := TrialLabels.table H N n
  have hti : t ∈ Ico 0 H := ⟨ht.1.le,ht.2⟩
  let j := (launchTime_step hw.1 hti).choose
  let W := sliceVelocity γ H₀ φ w Z Y₀ S T.time (launchTime j) Q t (u p t)
  have he : F.U t = sliceProfile γ H₀ φ w Z Y₀ S t (u p t) := by
    have he' : F.U t = gasPath γ H₀ φ (u p) t :=
      extendedPath_eq hH.le (gasPath γ H₀ φ (u p)) ⟨ht.1.le,ht.2.le⟩
    rw [he',gasPath,h.initial]
    rfl
  have hq : sliceQ φ w Y₀ (u p t) = bandsQ F.a F.d F.k t := by
    funext i
    rcases i with (l|i)|k <;> rfl
  have hvel : spatialSpeed F.a F.d F.k t = W := by
    rw [← hv]
    change F.v t = W
    funext i
    rcases i with (l|i)|k
    · have hy := (hal l).unique (aCenter_hasDerivAt l hder)
      rw [actualRate,dite_eq_left hti] at hy
      exact hy
    · have hy := (hdr i).unique (dCenter_hasDerivAt i hder)
      rw [actualRate,dite_eq_left hti] at hy
      exact hy
    · rfl
  have hf : spatialField (ν := Fin (10*N)) γ F.a F.d H₀ w S t =
      sliceField γ H₀ w Z S t (u p t) := by
    have h₀ : (fun i => F.a.X i 0) = Z := by
      change (u p 0).1.1 = Z
      rw [h.initial]
      rfl
    unfold spatialField spatialMass
    rw [h₀]
    rfl
  rw [actualRate,dite_eq_left hti,he]
  change sliceFlux γ H₀ φ w Z Y₀ S T.time (launchTime j) Q t (u p t) = _
  unfold spatialPhi trialPhi
  rw [hvel,hf,← hq]
  rfl

end Glass.LeafTable

