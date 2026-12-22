import Next.SliceBound

/-! §§7.2–7.3. Reconstruction throughout the entire instantaneous mass region. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {L : ℕ} {κ ν : Type}

variable [Fintype κ] [Fintype ν] {H₀ φ : ℝ → ℝ} {γ w : ℝ}

theorem slice_reconstruction (hg : 1 < γ) (p : Glass.State) :
    ∃ R δ C : ℝ, 0 < R ∧ 0 < δ ∧ 0 < C ∧
      ∀ {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν] {H₀ φ : ℝ → ℝ} {w : ℝ},
      IsCutProfile H₀ → IsLeafKernel φ → 0 < w →
      ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ) (v : SliceState L κ ν)
        (V : ℝ), positiveTotal v.2.1 ≤ 2 * V → V ≤ δ →
        v.2.2 ∈ closedBall (stateMatrix γ p) R →
        ∃ u : Profile, Reconstructed γ (sliceR γ H₀ φ w Z Y S t v) (toTri v.2.2) (C * V) u := by
  obtain ⟨R,hR,htri⟩ := toTri_ball γ p
  obtain ⟨δ,C,hδ,hC,h⟩ := spatial_reconstruction hg (stateMatrix γ p)
  refine ⟨R,min δ (1/2),C,hR,by positivity,hC,?_⟩
  intro L κ ν _ _ H₀ φ w hc hφ hw Z Y S t v V hv hV hm
  have hn := hv.trans (by linarith only [(le_min_iff.mp hV).2] : 2 * V ≤ 1)
  obtain ⟨⟨a,u,b,ha,hb,he⟩,hp⟩ := htri _ hm
  rw [he] at hp ⊢
  have hq := sliceQ_spec hφ hw Y v
  obtain ⟨W,hpos,hder,hmean,hbound,huniq⟩ := h (sliceQ φ w Y v)
    (sliceField γ H₀ w Z S t v) (sliceField_label hc Z S t hn)
    (fun i => (hq i).1) (fun i => (hq i).2.1) (fun i => (hq i).2.2.1)
    V ((sliceQ_total hφ hw Y v).trans_le hv) (le_min_iff.mp hV).1 a u b ha hb hp
  let u : Profile := stateMatrixInverse γ ∘ W
  have hu : stateMatrix γ ∘ u = W := by
    funext x
    change stateMatrix γ (stateMatrixInverse γ (W x)) = W x
    obtain ⟨a,b,c,ha,hc,heq⟩ := hpos x
    rw [heq,stateMatrixInverse_right hg ha hc]
  refine ⟨u,fun x => gasState_physical hg _ _ _,?_,?_,?_⟩
  · rw [hu]
    exact ⟨hder,hmean⟩
  · intro x
    change ‖(stateMatrix γ ∘ u) x - _‖ ≤ _
    rw [hu]
    exact hbound x
  · intro T ht
    rw [hu]
    exact huniq T ht.1 ht.2

end Glass.LeafTable

