import Paper.Sections.PhysicalCriterion
import Paper.Sections.ReverseTarget
import Paper.Sections.Schedule
import Mathlib.Analysis.SpecificLimits.Basic

/-! §9. Sufficient residual bounds for the compactness clause of Lemma 6.1.
Index n is one less than the paper's number of generations. -/
noncomputable section
open Set Real Filter Metric MeasureTheory
open scoped Topology
namespace Glass
variable {γ c b C H : ℝ}

def trialError (c b : ℝ) (n k : ℕ) : ℝ :=
  √(meshWidth 0 k) + generationMass c b n ^ 2

theorem trial_error_zero (c b : ℝ) {N k : ℕ → ℕ} (hn : StrictMono N)
    (hk : ∀ j, N j ≤ k j) :
    Tendsto (fun j => trialError c b (N j) (k j)) atTop (𝓝 0) := by
  have ht := tendsto_atTop_mono hk hn.tendsto_atTop
  have hq : Tendsto (fun j => (k j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  have h₁ : Tendsto (fun j => meshWidth 0 (k j)) atTop (𝓝 0) := by
    simpa [meshWidth] using
      (tendsto_const_nhds (x := (1:ℝ))).div_atTop (hq.const_mul_atTop (by norm_num : (0:ℝ) < 8))
  have hg : Tendsto (fun j => (4:ℝ)^N j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).comp hn.tendsto_atTop
  have h₂ := (tendsto_const_nhds (x := b)).div_atTop hg
  simpa [trialError,generationMass] using
    h₁.sqrt.add (((h₂.pow 3).const_mul (√c)).pow 2)

def TrialEstimate (γ H M η : ℝ) (D : Test → ℝ) (U : Path) : Prop :=
  StripMeasurable 1 H U ∧
  (∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, l1 1 (U t) (U s) ≤ M*|t-s| + M*η) ∧
  (∀ i : Fin 3, ∀ φ : Test, IsTest 1 H φ →
    |weak 1 H U (fun u => u i) (fun u => -(flux γ u i)) φ| ≤ D φ * η) ∧
  ∀ φ : Test, IsTest 1 H φ → (∀ z, 0 ≤ φ z) →
    -(D φ * η) ≤ weak 1 H U (entropy γ) (fun _ => 0) φ

theorem reverse_family_of_estimates (hg : 1 < γ) (hh : 0 < H) (hr : 0 < C*b)
    (hp : closedBall (reference γ) (C*b) ⊆ {u | Physical γ u})
    (k₀ : ℕ → ℕ) (h₀ : ∀ n, 0 < k₀ n) (h₁ : ∀ n, n ≤ k₀ n)
    (d : ∀ n k, k₀ n ≤ k → ReverseData k c b)
    (hc : ∀ n k h, ReverseConditions γ C H (d n k h))
    (M : ℝ) (D : Test → ℝ)
    (hd : ∀ n k h U, FixedTrial (d n k h) U →
      TrialEstimate γ H M (trialError c b n k) D U) :
    ReverseFamily γ c b C H := by
  refine ⟨k₀,h₀,d,hc,?_⟩
  intro N hN k hk U hu
  have hB (j : ℕ) : Budget 1 H (reference γ) (C*b) (U j) := by
    obtain ⟨w,y,hy,he⟩ := hu j
    rw [he]
    exact ((hc _ _ (hk j)).2.2.2.2.2 w y hy).2.1
  let a := fun j => trialError c b (N j) (k j)
  have ha : Tendsto a atTop (𝓝 0) :=
    trial_error_zero c b hN (fun j => (h₁ _).trans (hk j))
  have hA (t : ℝ) : Tendsto (fun j => t*a j) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.const_mul t
  have hu' (j) := hd _ _ _ _ (hu j)
  have hw (i : Fin 3) (φ : Test) (ht : IsTest 1 H φ) :
      Tendsto (fun j => weak 1 H (U j) (fun u => u i) (fun u => -(flux γ u i)) φ)
        atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun j => D φ * a j)
    · intro j
      exact (hu' j).2.2.1 i φ ht
    · exact hA _
  have he (φ : Test) (ht : IsTest 1 H φ) (hn : ∀ z, 0 ≤ φ z) :
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ j, e j ≤ weak 1 H (U j) (entropy γ) (fun _ => 0) φ := by
    exact ⟨fun j => -(D φ * a j),by simpa using (hA (D φ)).neg,
      fun j => (hu' j).2.2.2 φ ht hn⟩
  obtain ⟨W,σ,hs,hb,_,had,hconv⟩ :=
    entropy_trial_limit hg one_pos hh hr hp (V := U) (fun j => (hB j).2)
      (hA M) (fun j => (hu' j).2.1) (fun j => (hu' j).1) hw he
  exact ⟨W,σ,hs,hb.1,had,hconv⟩

end Glass
