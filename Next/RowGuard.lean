import Next.RowValid

/-! §§8.1–8.4. Prove the adjacent gaps before using the untruncated
motion law. The auxiliary zero slots here enter no timing assertion. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

def SplitAt (γ H c b : ℝ) (H₀ : ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {φ : ℝ → ℝ},
      F.Valid γ (reference γ) c b → IsLeafKernel φ →
      (∀ i, F.a.φ i = leafShape φ ((meshWidth 0 N)^5)) →
      SharedSpeed F.a H₀ (meshWidth 0 N) → GuardedMotion γ F H₀ →
      (∀ᵐ t ∂dx H, CenterFlow F t) →
      ∀ t ∈ Icc 0 H, AdjacentGaps F.a H₀ (meshWidth 0 N) t

theorem eventually_split (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
      ∀ᶠ N : ℕ in atTop, SplitAt γ H c b H₀ N :=
  guarded_split hg hH hc

variable {G : SourceField c b σ} {u : Branch c b σ → ℝ → EState H N n}

theorem Solves.row_source (h : Solves γ H₀ hw (centreField γ H₀ φ G) u)
    (hr : SliceRange γ (reference γ) r δ C) (hH : 0 ≤ H)
    (hg : 1 < γ) (hb : 0 ≤ b) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) {M B : ℝ} (hB : B ≤ δ)
    (hs : ∀ p, StrictVelocities H N n
      (actualRate hw.1 (sampled H₀ hw (centreField γ H₀ φ G)) p (u p)))
    (hsplit : SplitAt γ H c b H₀ N) (hf : count H N n * (meshWidth 0 N)^3 ≤ 1/16)
    (P : Branch c b σ → Allocation H N n)
    (hm : ∀ p t, t ∈ Icc 0 H → u p t ∈ massRegion γ M B r H N n) :
    let F := h.read hφ hs P (fun z => extendedPath hH (gasPath γ H₀ φ (u z)))
    (∀ p, RowLaws γ H₀ hw σ (F p) (u p)
      (actualRate hw.1 (sampled H₀ hw (centreField γ H₀ φ G)) p (u p))) →
    ∀ p, SourceLaws γ H₀ hw σ (F p) (u p)
      (actualRate hw.1 (sampled H₀ hw (centreField γ H₀ φ G)) p (u p)) := by
  intro F hl p
  have hv := h.row_valid hr hH hg hb hc hφ hB hs P hm hl p
  have hflow := assembled_flow γ H₀ (h.lip p).choose_spec (h.acoustic (hs p)) hφ hw.1
    (P p) (extendedPath hH (gasPath γ H₀ φ (u p)))
  have hgap := hsplit (F := F p) hv hφ (fun _ => rfl) (h.shared hH hc hφ hs P p hf)
    (h.guarded_motion hH hc hφ hs P p hf) hflow
  refine ⟨(hl p).flux,(hl p).data,(hl p).rates,(hl p).route,(hl p).rows,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hgap t ht

end Glass.LeafTable

