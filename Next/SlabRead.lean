import Next.TiePath
import Paper.Sections.InsideRates

/-! §§7–8. Read the allocations on the slab alone. Constant time
extension and uniqueness give agreement of the full paths at a tie. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
local instance slabMatrixSpace : MeasurableSpace GasMatrix := borel GasMatrix
local instance slabMatrixBorel : BorelSpace GasMatrix := ⟨rfl⟩

variable {H γ c b : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

def slabTime (hH : 0 ≤ H) (t : ℝ) : Icc (0:ℝ) H :=
  ⟨max 0 (min H t),le_max_left _ _,max_le hH (min_le_left _ _)⟩

def extendedPath (hH : 0 ≤ H) (U : Path) (t : ℝ) := U (slabTime hH t)

theorem slabTime_continuous (hH : 0 ≤ H) : Continuous (slabTime hH) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem extendedPath_eq (hH : 0 ≤ H) (U : Path) {t : ℝ} (ht : t ∈ Icc 0 H) :
    extendedPath hH U t = U t := by
  simp only [extendedPath,slabTime,min_eq_right ht.2,max_eq_right ht.1]

set_option maxHeartbeats 700000 in
theorem extendedPath_measurable (hH : 0 ≤ H) (U : Path)
    (hm : Measurable (fun q : Icc (0:ℝ) H × ℝ => trialZ γ U q.1 q.2)) :
    Measurable (Function.uncurry (trialZ γ (extendedPath hH U))) :=
  by
    let f : ℝ × ℝ → Icc (0:ℝ) H × ℝ := fun q => (slabTime hH q.1,q.2)
    have hf : Measurable f :=
      ((slabTime_continuous hH).measurable.comp measurable_fst).prodMk measurable_snd
    change Measurable ((fun q : Icc (0:ℝ) H × ℝ => trialZ γ U q.1 q.2) ∘ f)
    exact hm.comp hf

structure SlabLaws (γ : ℝ) (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (σ : Order H N n) (F : FieldRun H N n) (v g : ℝ → EState H N n) : Prop where
  profile : ∃ D, ∀ t ∈ Icc 0 H, Reconstructed γ
    (spatialR γ F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n) t)
    (v t).2.2 D (F.U t)
  flux : ∀ᵐ t ∂volume.restrict (Icc 0 H), (g t).2.2 =
    -(∫ x in (0:ℝ)..1, stateMatrix γ (F.U t x) *
      spatialPhi γ F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n) t x)
  data : MeasurableRows F.P
  rates : ReadsRate F g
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

theorem SlabLaws.point {F : FieldRun H N n} {v g : ℝ → EState H N n}
    (h : SlabLaws γ H₀ hw σ F v g) (hc : IsCutProfile H₀)
    (hm : Measurable (Function.uncurry (trialZ γ F.U))) : PointLaws γ H₀ hw σ F v g :=
  ⟨h.profile,hm,h.flux,h.data,h.rates,(h.rows.inside hc).equations,
    h.principal,h.route,h.launch,h.rows,h.wave⟩

variable {A : Fields H c b N n} {M B R : Order H N n → ℝ}
    {u : States H c b N n}

def SlabReadout (hH : 0 ≤ H) (hφ : IsLeafKernel φ) {u : States H c b N n}
    (h : FieldSolution γ H₀ hw A M B R u) : Prop :=
  ∃ (hs : ∀ σ p, StrictVelocities H N n
      (actualRate hw.1 (sampled H₀ hw (A σ)) p (u σ p)))
    (P : ∀ σ : Order H N n, Branch c b σ → Allocation H N n)
    (U : ∀ σ : Order H N n, Branch c b σ → Path),
    (∀ σ, ContinuousOn (fun q : Branch c b σ × ℝ × ℝ => U σ q.1 q.2.1 q.2.2)
      (univ ×ˢ Icc 0 H ×ˢ Icc 0 1)) ∧
    (∀ σ p, Measurable (fun q : Icc (0:ℝ) H × ℝ => trialZ γ (U σ p) q.1 q.2)) ∧
    (∀ σ p, SlabLaws γ H₀ hw σ
      ((h.solve σ).read hφ (hs σ) (P σ) (fun z => extendedPath hH (U σ z)) p) (u σ p)
      (actualRate hw.1 (sampled H₀ hw (A σ)) p (u σ p))) ∧
    ∀ σ ρ x (i : x ∈ chamber σ) (j : x ∈ chamber ρ),
      IntertwinesAlong H₀ hw (A σ) (A ρ) ⟨x,i⟩ ⟨x,j⟩ (u σ ⟨x,i⟩)

theorem SlabReadout.readout {hH : 0 ≤ H} {hφ : IsLeafKernel φ}
    {h : FieldSolution γ H₀ hw A M B R u}
    (ha : SlabReadout hH hφ h) (hg : 1 < γ) (hc : IsCutProfile H₀) : Readout hφ h := by
  obtain ⟨hs,P,U,hu,hm,hp,he⟩ := ha
  let V := fun (σ : Order H N n) (p : Branch c b σ) => extendedPath hH (U σ p)
  have hv (σ p) := (hp σ p).point hc (extendedPath_measurable hH (U σ p) (hm σ p))
  refine ⟨hs,P,V,?_,hv,?_⟩
  · intro σ
    apply (hu σ).congr
    intro q hq
    exact congrFun (extendedPath_eq hH (U σ q.1) hq.2.1) _
  intro σ ρ x i j
  have hh := he σ ρ x i j
  refine ⟨hh,?_⟩
  have hu' := h.path_eq hg hH hφ hs P V hv hh
  funext t
  let s := slabTime hH t
  have hst : V σ ⟨x,i⟩ s = V ρ ⟨x,j⟩ s := hu' s.property
  dsimp only [V] at hst
  rw [extendedPath_eq hH _ s.property,extendedPath_eq hH _ s.property] at hst
  exact hst

end Glass.LeafTable
