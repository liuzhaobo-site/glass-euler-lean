import Next.SourceBounds
import Next.SourceFamily

/-! §8.4. A source term for the signed balances and matrix mean suffices,
provided it obeys the crossing rules and the continuation estimates. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

def SourceModel (γ H c b : ℝ) (H₀ : ℝ → ℝ) (hφ : IsLeafKernel φ) (n N : ℕ)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) : Prop :=
  ∃ (r δ C K D : ℝ) (G : Sources H c b N n) (M B : Order H N n → ℝ),
    SpeedRange γ r δ C K D ∧
    (∀ σ, 2*H < M σ ∧ 11*b < B σ ∧ B σ ≤ δ ∧
      ∃ k, SourceBounds γ H₀ φ hw (G σ) k (M σ) (B σ) r) ∧
    ∀ (hH : 0 ≤ H) u E (h : FieldSolution γ H₀ hw (withCentres γ H₀ φ G)
      (fun σ => M σ + 1) E (fun _ => r + 1) u),
      InsideTotal γ M B (fun _ => r) u → SourceReadout hH hφ h

theorem SourceModel.total {hφ : IsLeafKernel φ}
    (h : SourceModel γ H c b H₀ hφ n N hw)
    (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hb : b ∈ Icc (0:ℝ) 1) (hc' : c ≤ 1)
    (hf : count H N n * (meshWidth 0 N)^3 ≤ 1/16) :
    TotalModel γ H c b H₀ hφ n N hw := by
  obtain ⟨r,δ,C,K,D,G,M,B,hr,hbnd,hrd⟩ := h
  refine ⟨withCentres γ H₀ φ G,M,B,fun _ => r,?_,?_⟩
  · intro σ
    obtain ⟨hm,hb',hB,k,hs⟩ := hbnd σ
    exact ⟨(centreField_right γ H₀ φ (G σ)).before,
      hs.full hr hg hH hc hφ hb hc' hm hb' hB⟩
  · intro hH' u E hu hi
    exact (hrd hH' u E hu hi).slab hr hg hc (fun σ => (hbnd σ).2.2.1) hi hf

end Glass.LeafTable

