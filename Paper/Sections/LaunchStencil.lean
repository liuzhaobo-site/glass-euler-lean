import Paper.Sections.OrdinaryLaunchWindow
import Paper.Sections.LaunchGrid

/-! §8.1. Convert the normalized grid formula into a bound on the
weight within a single launch step. A fixed row may be used when silent. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

variable {τ : κ → ℝ} {p : κ → ℝ}

/-- A row is indexed by candidates in one batch. The values on the
grid are computed at the launch time, including the principal distances. -/
def LaunchStencil (F : MeshRun (Fin L) κ ν N n H) (S : Finset κ) (H₀ : ℝ → ℝ)
    (τ : κ → ℝ) (p : κ → ℝ) : Prop :=
  let w := meshWidth 0 N
  ∃ (t y : ℝ) (e : Fin (launchSize w) ↪ κ) (r : Fin (Fintype.card S) ≃ ↥S),
    (∀ i, e i ∉ S ∧ τ (e i) = t ∧ F.d.X (e i) t = launchGrid w y i) ∧
    (∀ i, p (e i) = launchWeight H₀ w (launchGrid w y) (fun j => F.d.X (r j) t) i) ∧
    ∀ i ∉ range e, p i = 0

omit [Fintype ν] in
theorem LaunchStencil.weights (h : LaunchStencil F S H₀ τ p) (hc : IsCutProfile H₀)
    (hw : 0 < meshWidth 0 N) (hr : meshWidth 0 N ≤ launchResolution (Fintype.card S)) :
    let w := meshWidth 0 N
    (∀ i, p i ≤ 4*√w*(∑ j with τ j = τ i, p j)) ∧
    ∀ i, 0 < p i → ∀ j ∈ S, w < |F.d.X i (τ i) - F.d.X j (τ i)| := by
  intro w
  obtain ⟨t,y,e,r,he,hp,hz⟩ := h
  obtain ⟨hs,hb,hl⟩ := launchGrid_weights hc hw hr y (fun j => F.d.X (r j) t)
  have hn (i) : 0 ≤ p i := by
    by_cases hi : i ∈ range e
    · obtain ⟨k,rfl⟩ := hi
      rw [hp]
      exact (hb k).1
    exact (hz i hi).ge
  constructor
  · intro i
    by_cases hi : i ∈ range e
    · obtain ⟨k,rfl⟩ := hi
      have hsum : 1 ≤ ∑ j with τ j = τ (e k), p j := by
        have hsub : Finset.univ.map e ⊆ Finset.univ.filter (fun j => τ j = τ (e k)) := by
          intro j hj
          obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(he l).2.1.trans (he k).2.1.symm⟩
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hn j))
        rw [Finset.sum_map]
        simp_rw [hp]
        exact hs.ge
      rw [hp]
      exact (hb k).2.trans (le_mul_of_one_le_right (by positivity) hsum)
    rw [hz i hi]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hn j)
  intro i hi j hj
  have hi' : i ∈ range e := Classical.byContradiction fun h => hi.ne' (hz i h)
  obtain ⟨k,rfl⟩ := hi'
  rw [hp] at hi
  obtain ⟨u,hu⟩ := r.surjective ⟨j,hj⟩
  rw [(he k).2.1,(he k).2.2]
  simpa only [hu] using hl k hi u

end Glass
