import Paper.Sections.ReverseTarget

/-! Lemma 6.1. The precision may tend to infinity with repetitions.
At each precision one may also impose a larger mesh denominator. -/

open Set Filter
namespace Glass

def ReverseFamilyLimit (γ c b C H : ℝ) : Prop :=
  ∃ k₀ : ℕ → ℕ, (∀ n, 0 < k₀ n) ∧
    ∃ d : ∀ n k, k₀ n ≤ k → ReverseData k c b,
      (∀ n k h, ReverseConditions γ C H (d n k h)) ∧
      ∀ N : ℕ → ℕ, Tendsto N atTop atTop → ∀ k : ℕ → ℕ, ∀ hk : ∀ j, k₀ (N j) ≤ k j,
        ∀ U : ℕ → Path, (∀ j, FixedTrial (d (N j) (k j) (hk j)) (U j)) →
        ∃ V : Path, ∃ σ : ℕ → ℕ, StrictMono σ ∧ TimeContinuous 1 H V ∧
          Admissible γ 1 H (fun t => V (H-t)) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 H, l1 1 (U (σ j) t) (V t) < ε

variable {γ c b C H : ℝ}

theorem ReverseFamily.limit (h : ReverseFamily γ c b C H) :
    ReverseFamilyLimit γ c b C H := by
  obtain ⟨k₀,h₀,d,hd,hlim⟩ := h
  refine ⟨k₀,h₀,d,hd,?_⟩
  intro N hN k hk U hU
  obtain ⟨φ,hφ,hNφ⟩ := strictMono_subseq_of_tendsto_atTop hN
  obtain ⟨V,σ,hσ,hV,ha,hc⟩ := hlim (N ∘ φ) hNφ (k ∘ φ)
    (fun j => hk (φ j)) (U ∘ φ) (fun j => hU (φ j))
  exact ⟨V,φ ∘ σ,hφ.comp hσ,hV,ha,hc⟩

theorem ReverseFamily.refine (h : ReverseFamily γ c b C H) (m : ℕ → ℕ) :
    ∃ k₀ : ℕ → ℕ, (∀ n, m n ≤ k₀ n) ∧ (∀ n, 0 < k₀ n) ∧
      ∃ d : ∀ n k, k₀ n ≤ k → ReverseData k c b,
        (∀ n k h, ReverseConditions γ C H (d n k h)) ∧
        ∀ N : ℕ → ℕ, StrictMono N → ∀ k : ℕ → ℕ, ∀ hk : ∀ j, k₀ (N j) ≤ k j,
          ∀ U : ℕ → Path, (∀ j, FixedTrial (d (N j) (k j) (hk j)) (U j)) →
          ∃ V : Path, ∃ σ : ℕ → ℕ, StrictMono σ ∧ TimeContinuous 1 H V ∧
            Admissible γ 1 H (fun t => V (H-t)) ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 H, l1 1 (U (σ j) t) (V t) < ε := by
  obtain ⟨k₀,h₀,d,hd,hlim⟩ := h
  refine ⟨fun n => max (k₀ n) (m n),fun _ => le_max_right _ _,
    fun n => (h₀ n).trans_le (le_max_left _ _),
    fun n k hk => d n k ((le_max_left _ _).trans hk),
    fun n k hk => hd n k ((le_max_left _ _).trans hk),?_⟩
  intro N hN k hk U hU
  exact hlim N hN k (fun j => (le_max_left _ _).trans (hk j)) U hU

end Glass
