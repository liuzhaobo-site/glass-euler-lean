import Next.CentreField
import Next.PriorAgree

/-! §8.1. Equality within a group is independent of gaps between groups. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

variable {G : SourceField c b σ}
    (h : Solves γ H₀ hw (centreField γ H₀ φ G) u)
    (hH : 0 ≤ H) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hs : ∀ p, StrictVelocities H N n
      (actualRate hw.1 (sampled H₀ hw (centreField γ H₀ φ G)) p (u p)))
    (P : Branch c b σ → Allocation H N n) (p : Branch c b σ)
    (hf : count H N n * (meshWidth 0 N)^3 ≤ 1/16)

include hc hf in
theorem Solves.shared :
    let F := h.read hφ hs P (fun z => extendedPath hH (gasPath γ H₀ φ (u z))) p
    SharedSpeed F.a H₀ (meshWidth 0 N) := by
  intro F
  refine ⟨?_,hf,?_⟩
  · change Monotone (u p 0).1.1
    rw [h.initial]
    exact p.property
  intro l i
  have hder := h.derivatives p
  rw [← restrict_Ioo_eq_restrict_Icc] at hder ⊢
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hder] with t ht hd
  intro hp
  change deriv (fun s => (u p s).1.1 i) t = deriv (fun s => (u p s).1.1 l) t
  rw [(aCenter_hasDerivAt i hd).deriv,(aCenter_hasDerivAt l hd).deriv,h.left_rate p ⟨ht.1.le,ht.2⟩]
  exact (leftVelocity_eq_of_pattern (l := l) (i := i) γ φ hc hw.1 _ _ _ _ _ hp).symm

end Glass.LeafTable

