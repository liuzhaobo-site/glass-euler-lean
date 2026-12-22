import Next.SourceRead

/-! §8.4. Assemble the readout from the source rates and spatial rows. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

abbrev Sources (H c b : ℝ) (N n : ℕ) := ∀ σ : Order H N n, SourceField c b σ

def withCentres (γ : ℝ) (H₀ φ : ℝ → ℝ) (G : Sources H c b N n) : Fields H c b N n :=
  fun σ => centreField γ H₀ φ (G σ)

variable {G : Sources H c b N n} {M B R : Order H N n → ℝ} {u : States H c b N n}

def SourceReadout (hH : 0 ≤ H) (hφ : IsLeafKernel φ)
    (h : FieldSolution γ H₀ hw (withCentres γ H₀ φ G) M B R u) : Prop :=
  let A := withCentres γ H₀ φ G
  ∀ hs : ∀ σ p, StrictVelocities H N n (actualRate hw.1 (sampled H₀ hw (A σ)) p (u σ p)),
  ∃ P : ∀ σ : Order H N n, Branch c b σ → Allocation H N n,
    (∀ σ p, SourceLaws γ H₀ hw σ
      ((h.solve σ).read hφ (hs σ) (P σ)
        (fun z => extendedPath hH (gasPath γ H₀ φ (u σ z))) p)
      (u σ p) (actualRate hw.1 (sampled H₀ hw (A σ)) p (u σ p))) ∧
    ∀ σ ρ x (i : x ∈ chamber σ) (j : x ∈ chamber ρ),
      IntertwinesAlong H₀ hw (A σ) (A ρ) ⟨x,i⟩ ⟨x,j⟩ (u σ ⟨x,i⟩)

theorem SourceReadout.slab {hH : 0 ≤ H} {hφ : IsLeafKernel φ}
    {h : FieldSolution γ H₀ hw (withCentres γ H₀ φ G) M B R u}
    (hl : SourceReadout hH hφ h) (hr : SpeedRange γ r δ C K D)
    (hg : 1 < γ) (hc : IsCutProfile H₀)
    {m b' : Order H N n → ℝ} (hB : ∀ σ, b' σ ≤ δ)
    (hi : InsideTotal γ m b' (fun _ => r) u)
    (hf : count H N n * (meshWidth 0 N)^3 ≤ 1/16) : SlabReadout hH hφ h := by
  have hm (σ p t) (ht : t ∈ Icc 0 H) : u σ p t ∈ massRegion γ (m σ) (b' σ) r H N n :=
    interior_subset (hi σ p t ht)
  have hs (σ p) := (h.solve σ).strict_speed hr hg hc hφ (hB σ) p (hm σ p)
  obtain ⟨P,hp,he⟩ := hl hs
  have hu (σ) := (h.solve σ).gas_continuous hr.toSliceRange hg hc hφ (hB σ) (hm σ)
  refine ⟨hs,P,fun σ p => gasPath γ H₀ φ (u σ p),?_,fun σ => (hu σ).2,?_,he⟩
  · intro σ
    exact (hu σ).1.mono (fun q hq => ⟨hq.1,hq.2.1,mem_univ _⟩)
  · intro σ p
    exact (h.solve σ).source_read hr.toSliceRange hH hc hφ (hB σ) (hs σ) (P σ)
      p (hm σ p) hf (hp σ p)

end Glass.LeafTable

