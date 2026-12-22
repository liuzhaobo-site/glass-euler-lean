import Next.BranchRaw
import Next.BranchLaunch
import Next.BranchMean
import Next.StateObservables

/-! §§7–9. Inputs still required of a physical vector field and its
spatial reconstruction. Separate instantaneous laws from their integrated
and parameter-dependent consequences. -/
noncomputable section
open Set Real MeasureTheory
open scoped NNReal Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

local instance readMatrixSpace : MeasurableSpace GasMatrix := borel GasMatrix
local instance readMatrixBorel : BorelSpace GasMatrix := ⟨rfl⟩

variable {H γ c b : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

structure PointLaws (γ : ℝ) (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (σ : Order H N n) (F : FieldRun H N n) (v g : ℝ → EState H N n) : Prop where
  profile : ∃ D, ∀ t ∈ Icc 0 H, Reconstructed γ
    (spatialR γ F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n) t)
    (v t).2.2 D (F.U t)
  measured : Measurable (Function.uncurry (trialZ γ F.U))
  flux : ∀ᵐ t ∂volume.restrict (Icc 0 H), (g t).2.2 =
    -(∫ x in (0:ℝ)..1, stateMatrix γ (F.U t x) *
      spatialPhi γ F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n) t x)
  data : MeasurableRows F.P
  rates : ReadsRate F g
  equation : BookEquations F.a F.d F.k F.P γ F.U F.v F.R
  principal : PrincipalMotion γ F (principalSet H N n)
  route : ∀ j : LaunchBatch H N, ∀ᵐ t ∂volume.restrict (Ico (launchTime j) (launchEnd j)),
    ∀ᵐ x : ℝ, (¬ Silent (F.P t x) → x ∈ meshCell 0 N (F.P t x).dest.val) ∧
      (∀ a, (F.P t x).payer a = σ.symm (comp H N n (a,j))) ∧
      (F.P t x).w = atLaunch H₀ hw j (v (launchTime j)) (F.P t x).dest
  launch : ∀ i ∉ principalSet H N n, ∀ᵐ t ∂volume.restrict
    (Icc ((TrialLabels.table H N n).time i) H),
    F.v t (ld i) = -acousticC γ (log (pressure γ (F.U t (F.d.X i t))))
      (entropy γ (F.U t (F.d.X i t)))
  rows : MeshRows γ F H₀ (Equiv.refl _) (sortedTag σ)
    (DyadicLabel.indices (TrialLabels.embed H N n)) (principalSet H N n)
  wave : WaveMotion γ F H₀

def Solves.read (h : Solves γ H₀ hw A u) (hφ : IsLeafKernel φ)
    (hs : ∀ p, StrictVelocities H N n (actualRate hw.1 (sampled H₀ hw A) p (u p)))
    (P : Branch c b σ → Allocation H N n) (U : Branch c b σ → Path) (p : Branch c b σ) :
    FieldRun H N n :=
  assemble γ H₀ (h.lip p).choose_spec (h.acoustic (hs p)) hφ hw.1 (P p) (U p)

theorem Solves.read_laws (h : Solves γ H₀ hw A u) (hg : 1 < γ) (hH : 0 ≤ H)
    (hb : 0 ≤ b) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hv : Continuous (Function.uncurry u)) (hpre : BeforeLaunch H₀ hw A)
    (hs : ∀ p, StrictVelocities H N n (actualRate hw.1 (sampled H₀ hw A) p (u p)))
    (P : Branch c b σ → Allocation H N n) (U : Branch c b σ → Path)
    (hU : ContinuousOn (fun q : Branch c b σ × ℝ × ℝ => U q.1 q.2.1 q.2.2)
      (univ ×ˢ Icc 0 H ×ˢ Icc 0 1))
    (hp : ∀ p, PointLaws γ H₀ hw σ (h.read hφ hs P U p) (u p)
      (actualRate hw.1 (sampled H₀ hw A) p (u p))) :
    (∀ p, Laws γ H₀ φ (TrialLabels.embed H N n) (TrialLabels.table H N n) hw σ
      (h.read hφ hs P U p) p) ∧
      Varies σ (TrialLabels.embed H N n) (h.read hφ hs P U) := by
  let F := h.read hφ hs P U
  have hr (p) : ReadsState (F p) (u p) :=
    assembled_state γ H₀ (h.lip p).choose_spec (h.acoustic (hs p)) hφ hw.1 (P p) (U p)
  have hm (p) : BookMotion (F p).a (F p).d (F p).k γ (reference γ) (U p) (F p).A
      (F p).v (F p).m (F p).R := by
    obtain ⟨_,hd⟩ := (hp p).profile
    exact h.book hH hc (F p) hd (hp p).flux
  obtain ⟨hraw,hvar⟩ := h.raw_varies hH hb hr (fun p => (hp p).rates) hm
    (fun p => (hp p).data) (fun p => (hp p).equation) (fun p => (hp p).principal)
    (fun p => (h.acoustic (hs p)).left) hU
  refine ⟨?_,hvar⟩
  intro p
  have hl := (h.lip p).choose_spec
  have ha := h.acoustic (hs p)
  have hv' : Continuous (u p) := hv.comp (continuous_const.prodMk continuous_id)
  exact ⟨hraw p,fun _ => rfl,fun i => ⟨ha.right i,rfl⟩,fun _ => ⟨rfl,fun _ _ => rfl⟩,
    h.launchRule hpre p (F p) (hr p).xd (hp p).route,
    assembled_observables γ H₀ hl ha hφ hw.1 (P p) (U p) hg hc hv' (hp p).measured,
    fun t _ => assembled_speed γ H₀ hl ha hφ hw.1 (P p) (U p) t,
    (hp p).launch,(hp p).rows,
    assembled_generators γ H₀ hl ha hφ hw.1 (P p) (U p),
    assembled_flow γ H₀ hl ha hφ hw.1 (P p) (U p),(hp p).wave⟩

end Glass.LeafTable
