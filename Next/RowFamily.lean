import Next.RowGuard
import Next.SourceReverse

/-! §8.4. The source model without any separation hypothesis. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

variable {G : Sources H c b N n} {M B R : Order H N n → ℝ} {u : States H c b N n}

def RowReadout (hH : 0 ≤ H) (hφ : IsLeafKernel φ)
    (h : FieldSolution γ H₀ hw (withCentres γ H₀ φ G) M B R u) : Prop :=
  let A := withCentres γ H₀ φ G
  ∀ hs : ∀ σ p, StrictVelocities H N n (actualRate hw.1 (sampled H₀ hw (A σ)) p (u σ p)),
  ∃ P : ∀ σ : Order H N n, Branch c b σ → Allocation H N n,
    (∀ σ p, RowLaws γ H₀ hw σ
      ((h.solve σ).read hφ (hs σ) (P σ)
        (fun z => extendedPath hH (gasPath γ H₀ φ (u σ z))) p)
      (u σ p) (actualRate hw.1 (sampled H₀ hw (A σ)) p (u σ p))) ∧
    ∀ σ ρ x (i : x ∈ chamber σ) (j : x ∈ chamber ρ),
      IntertwinesAlong H₀ hw (A σ) (A ρ) ⟨x,i⟩ ⟨x,j⟩ (u σ ⟨x,i⟩)

theorem RowReadout.source {hH : 0 ≤ H} {hφ : IsLeafKernel φ}
    {h : FieldSolution γ H₀ hw (withCentres γ H₀ φ G) M B R u}
    (hl : RowReadout hH hφ h) (hr : SpeedRange γ r δ C K D)
    (hg : 1 < γ) (hc : IsCutProfile H₀)
    {m b' : Order H N n → ℝ} (hB : ∀ σ, b' σ ≤ δ)
    (hi : InsideTotal γ m b' (fun _ => r) u)
    (hb : 0 ≤ b) (hgap : SplitAt γ H c b H₀ N)
    (hf : count H N n * (meshWidth 0 N)^3 ≤ 1/16) : SourceReadout hH hφ h := by
  have hm (σ p t) (ht : t ∈ Icc 0 H) : u σ p t ∈ massRegion γ (m σ) (b' σ) r H N n :=
    interior_subset (hi σ p t ht)
  intro hs
  obtain ⟨P,hp,he⟩ := hl hs
  exact ⟨P,fun σ => (h.solve σ).row_source hr.toSliceRange hH hg hb hc hφ (hB σ)
    (hs σ) hgap hf (P σ) (hm σ) (hp σ),he⟩

def RowModel (γ H c b : ℝ) (H₀ : ℝ → ℝ) (hφ : IsLeafKernel φ) (n N : ℕ)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) : Prop :=
  ∃ (r δ C K D : ℝ) (G : Sources H c b N n) (M B : Order H N n → ℝ),
    SpeedRange γ r δ C K D ∧
    (∀ σ, 2*H < M σ ∧ 11*b < B σ ∧ B σ ≤ δ ∧
      ∃ k, SourceBounds γ H₀ φ hw (G σ) k (M σ) (B σ) r) ∧
    ∀ (hH : 0 ≤ H) u E (h : FieldSolution γ H₀ hw (withCentres γ H₀ φ G)
      (fun σ => M σ + 1) E (fun _ => r + 1) u),
      InsideTotal γ M B (fun _ => r) u → RowReadout hH hφ h

theorem RowModel.source {hφ : IsLeafKernel φ} (h : RowModel γ H c b H₀ hφ n N hw)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hb : 0 ≤ b)
    (hgap : SplitAt γ H c b H₀ N) (hf : count H N n * (meshWidth 0 N)^3 ≤ 1/16) :
    SourceModel γ H c b H₀ hφ n N hw := by
  obtain ⟨r,δ,C,K,D,G,m,b',hr,hbnd,hrd⟩ := h
  refine ⟨r,δ,C,K,D,G,m,b',hr,hbnd,?_⟩
  intro hH u E hu hi
  exact (hrd hH u E hu hi).source hr hg hc (fun σ => (hbnd σ).2.2.1) hi hb hgap hf

end Glass.LeafTable

