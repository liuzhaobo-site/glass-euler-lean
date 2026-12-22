import Next.BranchTotal
import Next.MeanProjection
import Next.ReconstructAt
import Next.StateAssembly

/-! §§7.3, 8.4. Reconstruct one physical profile from the current state.
The mean is projected before reconstruction. Negative balances and the
suprema of masses taken at different times are not part of this test. -/
noncomputable section
open Set Metric
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {N n : ℕ} {φ : ℝ → ℝ} {L : ℝ≥0} {v : ℝ → EState H N n}

theorem assembled_total (γ : ℝ) (H₀ : ℝ → ℝ)
    (hl : LipschitzOnWith L v (Icc 0 H)) (hs : AcousticPaths H N n v)
    (hφ : IsLeafKernel φ) (hw' : 0 < meshWidth 0 N)
    (P : Allocation H N n) (U : Path) (t : ℝ) :
    let F := assemble γ H₀ hl hs hφ hw' P U
    (∑ l, F.a.m l t) + (∑ i, F.d.m i t) + (∑ r, F.k.m r t) =
      positiveTotal (v t).2.1 := by
  intro F
  simp only [positiveTotal,Fintype.sum_sum_type]
  rfl

theorem projected_profile (hg : 1 < γ) :
    ∃ R₀ δ C : ℝ, 0 < R₀ ∧ 0 < δ ∧ 0 < C ∧
    ∀ {H : ℝ} {N n : ℕ} {M B R V : ℝ} {H₀ φ : ℝ → ℝ}
      {L : ℝ≥0} {v : ℝ → EState H N n}
      (hl : LipschitzOnWith L v (Icc 0 H)) (hs : AcousticPaths H N n v)
      (hφ : IsLeafKernel φ) (hw' : 0 < meshWidth 0 N) (P : Allocation H N n) (U : Path),
      IsCutProfile H₀ → R ≤ R₀ → B ≤ 2*V → V ≤ δ → ∀ t ∈ Icc 0 H,
      v t ∈ massRegion γ M B R H N n →
      let F := assemble γ H₀ hl hs hφ hw' P U
      ∃ f : Profile, Reconstructed γ
        (spatialR γ F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n) t)
        (toTri (v t).2.2) (C*V) f := by
  obtain ⟨R₀,h₀,hproj⟩ := toTri_ball γ (reference γ)
  obtain ⟨δ,C,hδ,hC,hrec⟩ := reconstruction_at hg (reference γ)
  refine ⟨R₀,δ,C,h₀,hδ,hC,?_⟩
  intro H N n M B R V H₀ φ L v hl hs hφ hw' P U hc hR hB hV t ht hx F
  have hmass : positiveTotal (v t).2.1 ≤ B := hx.2.1
  obtain ⟨ha,hp⟩ := hproj (v t).2.2 (closedBall_subset_closedBall hR hx.2.2)
  exact hrec F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n) _ hc ha hp V hV t ht
    ((assembled_total γ H₀ hl hs hφ hw' P U t).trans_le (hmass.trans hB))

/-- On a solved branch choose every time slice at once. Replacing the
placeholder path by the chosen one does not change the three bands. -/
theorem solved_profiles (hg : 1 < γ) :
    ∃ R₀ δ C : ℝ, 0 < R₀ ∧ 0 < δ ∧ 0 < C ∧
    ∀ {H c b : ℝ} {N n : ℕ} {M B R V : ℝ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
      {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
      {u : Branch c b σ → ℝ → EState H N n}
      (h : Solves γ H₀ hw A u) (p : Branch c b σ)
      (hs : StrictVelocities H N n (actualRate hw.1 (sampled H₀ hw A) p (u p)))
      (hφ : IsLeafKernel φ) (P : Allocation H N n),
      IsCutProfile H₀ → R ≤ R₀ → B ≤ 2*V → V ≤ δ →
      (∀ t ∈ Icc 0 H, u p t ∈ massRegion γ M B R H N n) →
      ∃ U : Path, let F := assemble γ H₀ (h.lip p).choose_spec (h.acoustic hs) hφ hw.1 P U
                  ∀ t ∈ Icc 0 H, Reconstructed γ
                    (spatialR γ F.a F.d F.k H₀ (meshWidth 0 N) (principalSet H N n) t)
                    (toTri (u p t).2.2) (C*V) (U t) := by
  obtain ⟨R₀,δ,C,h₀,hδ,hC,hr⟩ := projected_profile hg
  refine ⟨R₀,δ,C,h₀,hδ,hC,?_⟩
  intro H c b N n M B R V H₀ φ σ hw A u h p hs hφ P hc hR hB hV hx
  have hrec := hr (M := M) (h.lip p).choose_spec (h.acoustic hs) hφ hw.1 P 0 hc hR hB hV
  choose! U hU using fun t ht => hrec t ht (hx t ht)
  exact ⟨U,hU⟩

end Glass.LeafTable
