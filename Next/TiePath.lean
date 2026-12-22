import Next.TieSpatial
import Next.FieldFamily

/-! §8.4. Compare the physical profiles by uniqueness of reconstruction. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical NNReal Topology
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {H₀ φ : ℝ → ℝ} {N n : ℕ}

variable {A : Fields H c b N n} {M B R : Order H N n → ℝ}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

variable {u : States H c b N n}

theorem FieldSolution.path_eq (h : FieldSolution γ H₀ hw A M B R u)
    (hg : 1 < γ) (hH : 0 ≤ H) (hφ : IsLeafKernel φ)
    (hs : ∀ σ p, StrictVelocities H N n
      (actualRate hw.1 (sampled H₀ hw (A σ)) p (u σ p)))
    (P : ∀ σ : Order H N n, Branch c b σ → Allocation H N n)
    (U : ∀ σ : Order H N n, Branch c b σ → Path)
    (hp : ∀ σ p, PointLaws γ H₀ hw σ
      ((h.solve σ).read hφ (hs σ) (P σ) (U σ) p) (u σ p)
      (actualRate hw.1 (sampled H₀ hw (A σ)) p (u σ p)))
    {σ ρ : Order H N n} {x : Domain H c b N n} {i : x ∈ chamber σ} {j : x ∈ chamber ρ}
    (he : IntertwinesAlong H₀ hw (A σ) (A ρ) ⟨x,i⟩ ⟨x,j⟩ (u σ ⟨x,i⟩)) :
    EqOn (U σ ⟨x,i⟩) (U ρ ⟨x,j⟩) (Icc 0 H) := by
  let p : Branch c b σ := ⟨x,i⟩
  let q : Branch c b ρ := ⟨x,j⟩
  have htie := (h.solve σ).tie_along (h.solve ρ) hH he
  have hpos (l) : (u σ p 0).1.1 l = x.2.val.1.1 (σ l) := by
    rw [(h.solve σ).initial]
    rfl
  have hpos' (l) : (u ρ q 0).1.1 l = x.2.val.1.1 (ρ l) := by
    rw [(h.solve ρ).initial]
    rfl
  have hR := tie_spatial γ H₀ ((h.solve σ).lip p).choose_spec
    ((h.solve σ).acoustic (hs σ p)) ((h.solve ρ).lip q).choose_spec
    ((h.solve ρ).acoustic (hs ρ q)) hφ hw.1 (P σ p) (U σ p)
    (P ρ q) (U ρ q) i j hpos hpos' htie
  obtain ⟨_,hf⟩ := (hp σ p).profile
  obtain ⟨_,hg'⟩ := (hp ρ q).profile
  intro t ht
  have hm : (u ρ q t).2.2 = (u σ p t).2.2 :=
    (congrArg (fun e : EState H N n => e.2.2) (htie ht)).trans rfl
  apply Eq.symm
  apply (hf t ht).unique_state hg (hg' t ht).physical
  have hh := (hg' t ht).slice
  rw [hm] at hh
  exact (congrArg (fun R => SpatialSlice R (u σ p t).2.2
    (stateMatrix γ ∘ U ρ q t)) (hR ht)).mp hh

end Glass.LeafTable
