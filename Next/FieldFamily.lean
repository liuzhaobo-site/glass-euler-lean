import Next.BranchRead
import Next.BranchExtend
import Next.BranchData
import Next.BranchRegion
import Paper.Sections.SortedInputs

/-! §§8.4–9.3. The remaining finite field problem. Solve each sorting chart,
then extract the balance and trajectory data needed by the fixed point. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical NNReal Topology
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {H₀ φ : ℝ → ℝ} {N n : ℕ}

abbrev Fields (H c b : ℝ) (N n : ℕ) := ∀ σ : Order H N n, MatrixField c b σ
abbrev States (H c b : ℝ) (N n : ℕ) :=
  ∀ σ : Order H N n, Branch c b σ → ℝ → EState H N n

def LocalFields (γ : ℝ) (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (A : Fields H c b N n) (M B R : Order H N n → ℝ) : Prop :=
  ∀ σ, BeforeLaunch H₀ hw (A σ) ∧
    ∃ K, RegionBounds γ H₀ hw (A σ) K (M σ) (B σ) (R σ)

structure FieldSolution (γ : ℝ) (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (A : Fields H c b N n) (M B R : Order H N n → ℝ) (u : States H c b N n) : Prop where
  solve : ∀ σ, Solves γ H₀ hw (A σ) (u σ)
  cont : ∀ σ, Continuous (Function.uncurry (u σ))
  inside : ∀ σ p t, t ∈ Icc 0 H →
    u σ p t ∈ interior (region γ (M σ) (B σ) (R σ) H N n)

variable {A : Fields H c b N n} {M B R : Order H N n → ℝ}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

theorem LocalFields.solve (h : LocalFields γ H₀ hw A M B R)
    (hc : IsCutProfile H₀) (hH : 0 ≤ H) (hb : 0 < b)
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n))) :
    ∃ u, FieldSolution γ H₀ hw A M B R u := by
  have aux (σ : Order H N n) : ∃ v, Solves γ H₀ hw (A σ) v ∧
      Continuous (Function.uncurry v) ∧
      ∀ p t, t ∈ Icc 0 H → v p t ∈ interior (region γ (M σ) (B σ) (R σ) H N n) := by
    obtain ⟨K,hK⟩ := (h σ).2
    obtain ⟨u,hu,hi⟩ := hK.solve hc hH hb hr
    obtain ⟨v,hv,hv',he⟩ := hu.extend hH
    exact ⟨v,hv,hv',fun p t ht => (he p ht).symm ▸ hi p t ht⟩
  choose v hv hc' hi using aux
  exact ⟨v,hv,hc',hi⟩

def Readout (hφ : IsLeafKernel φ) {u : States H c b N n}
    (h : FieldSolution γ H₀ hw A M B R u) : Prop :=
  ∃ (hs : ∀ σ p, StrictVelocities H N n
      (actualRate hw.1 (sampled H₀ hw (A σ)) p (u σ p)))
    (P : ∀ σ : Order H N n, Branch c b σ → Allocation H N n)
    (U : ∀ σ : Order H N n, Branch c b σ → Path),
    (∀ σ, ContinuousOn (fun q : Branch c b σ × ℝ × ℝ => U σ q.1 q.2.1 q.2.2)
      (univ ×ˢ Icc 0 H ×ˢ Icc 0 1)) ∧
    (∀ σ p, PointLaws γ H₀ hw σ
      ((h.solve σ).read hφ (hs σ) (P σ) (U σ) p) (u σ p)
      (actualRate hw.1 (sampled H₀ hw (A σ)) p (u σ p))) ∧
    ∀ σ ρ x (i : x ∈ chamber σ) (j : x ∈ chamber ρ),
      IntertwinesAlong H₀ hw (A σ) (A ρ) ⟨x,i⟩ ⟨x,j⟩ (u σ ⟨x,i⟩) ∧
      U σ ⟨x,i⟩ = U ρ ⟨x,j⟩

def FieldModel (γ H c b : ℝ) (H₀ : ℝ → ℝ) (hφ : IsLeafKernel φ) (n N : ℕ)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) : Prop :=
  ∃ (A : Fields H c b N n) (M B R : Order H N n → ℝ),
    LocalFields γ H₀ hw A M B R ∧
    ∀ u (h : FieldSolution γ H₀ hw A M B R u), Readout hφ h

def Ready (γ H c b : ℝ) (H₀ φ : ℝ → ℝ) (n N : ℕ)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) : Prop :=
  let e := TrialLabels.embed H N n
  ∃ F : SortedFamily H c b N n (TrialLabels H N n),
    (∀ σ x, Laws γ H₀ φ e (TrialLabels.table H N n) hw σ (F σ x) x) ∧
    (∀ σ, Varies σ e (F σ)) ∧
    ∀ σ ρ x (i : x ∈ chamber σ) (j : x ∈ chamber ρ) τ υ,
      SameData e σ ρ
        (finish H₀ φ e σ (F σ ⟨x,i⟩) (⟨x,i⟩ : Branch c b σ) τ)
        (finish H₀ φ e ρ (F ρ ⟨x,j⟩) (⟨x,j⟩ : Branch c b ρ) υ)

theorem FieldModel.realize {hφ : IsLeafKernel φ}
    (h : FieldModel γ H c b H₀ hφ n N hw)
    (hg : 1 < γ) (hH : 0 ≤ H) (hb : 0 < b) (hc : IsCutProfile H₀)
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (hsmall : H * √(meshWidth 0 N) ≤ 1/2) : Ready γ H c b H₀ φ n N hw := by
  obtain ⟨A,M,B,R,hl,hd⟩ := h
  obtain ⟨u,hu⟩ := hl.solve hc hH hb hr
  obtain ⟨hs,P,U,hU,hp,ht⟩ := hd u hu
  let F : SortedFamily H c b N n (TrialLabels H N n) :=
    fun σ => (hu.solve σ).read hφ (hs σ) (P σ) (U σ)
  have hv (σ) := (hu.solve σ).read_laws hg hH hb.le hc hφ
    (hu.cont σ) (hl σ).1 (hs σ) (P σ) (U σ) (hU σ) (hp σ)
  have hx (σ p) : ReadsState (F σ p) (u σ p) :=
    assembled_state γ H₀ ((hu.solve σ).lip p).choose_spec
      ((hu.solve σ).acoustic (hs σ p)) hφ hw.1 (P σ p) (U σ p)
  refine ⟨F,fun σ => (hv σ).1,fun σ => (hv σ).2,?_⟩
  intro σ ρ x i j τ υ
  exact (hu.solve σ).same_data (hu.solve ρ) hc hH hb.le hsmall
    ((hv σ).1 ⟨x,i⟩).raw ((hv ρ).1 ⟨x,j⟩).raw (hx σ ⟨x,i⟩) (hx ρ ⟨x,j⟩)
    (hp σ ⟨x,i⟩).rates (hp ρ ⟨x,j⟩).rates (ht σ ρ x i j).1 (ht σ ρ x i j).2

end Glass.LeafTable
