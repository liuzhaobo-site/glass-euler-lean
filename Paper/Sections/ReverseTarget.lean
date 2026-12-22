import Paper.Sections.Characteristics
import Paper.Sections.Mesh
import Paper.Sections.Joint
import Paper.Sections.Attach

/-! Lemma 6.1. The structure stores only the trial data. All assertions about
the data and all asymptotic properties are external predicates. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff ENNReal
namespace Glass

abbrev Weights (k : ℕ) (c b : ℝ) := {w // BaseWeights 0 k c b w}
abbrev AuxSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure ReverseData (k : ℕ) (c b : ℝ) where
  dim : ℕ
  domain : Set (AuxSpace dim)
  update : Weights k c b × domain → domain
  path : Weights k c b × domain → Path

variable {k : ℕ} {c b γ C H : ℝ}

def TrialContinuous {A : Type*} [TopologicalSpace A] (H : ℝ) (U : A → Path) : Prop :=
  (∀ a, TimeContinuous 1 H (U a)) ∧
  ∀ a ε, 0 < ε → ∀ᶠ z in 𝓝 a, ∀ s ∈ Icc 0 H, l1 1 (U z s) (U a s) < ε

def ReverseEndpoint (γ C b : ℝ) {k : ℕ} {c : ℝ} (w : Weights k c b) (f : Profile) : Prop :=
  ∃ q v : ℝ, ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ Antitone S ∧
    (∀ x ≤ -1/4, S x = S (-1/4)) ∧ (∀ x ≥ 5/4, S x = S (5/4)) ∧
    eVariationOn S univ ≤ ENNReal.ofReal (C*b^6) ∧
    (∀ i : Fin (10*k), ∀ x ∈ meshCell 0 k i.val, x ∈ Ioo 0 1 → w.val i / meshWidth 0 k ≤ -deriv S x) ∧
    SliceEq 1 f (fun x => gasState γ q v (S x))

def ReverseConditions (γ C H : ℝ) (d : ReverseData k c b) : Prop :=
  d.domain.Nonempty ∧ IsCompact d.domain ∧ Convex ℝ d.domain ∧
  Continuous d.update ∧ TrialContinuous H d.path ∧
  ∀ w y, d.update (w,y) = y →
    SliceEq 1 (d.path (w,y) 0) (const (reference γ)) ∧
    Budget 1 H (reference γ) (C*b) (d.path (w,y)) ∧
    EntropyBudget γ 1 H (reference γ) (C*b^3) (d.path (w,y)) ∧
    ReverseEndpoint γ C b w (d.path (w,y) H)

def FixedTrial (d : ReverseData k c b) (U : Path) : Prop :=
  ∃ w y, d.update (w,y) = y ∧ U = d.path (w,y)

def ReverseFamily (γ c b C H : ℝ) : Prop :=
  ∃ k₀ : ℕ → ℕ, (∀ n, 0 < k₀ n) ∧
    ∃ d : ∀ n k, k₀ n ≤ k → ReverseData k c b,
      (∀ n k h, ReverseConditions γ C H (d n k h)) ∧
      ∀ N : ℕ → ℕ, StrictMono N → ∀ k : ℕ → ℕ, ∀ hk : ∀ j, k₀ (N j) ≤ k j,
        ∀ U : ℕ → Path, (∀ j, FixedTrial (d (N j) (k j) (hk j)) (U j)) →
        ∃ V : Path, ∃ σ : ℕ → ℕ, StrictMono σ ∧ TimeContinuous 1 H V ∧
          Admissible γ 1 H (fun t => V (H-t)) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 H, l1 1 (U (σ j) t) (V t) < ε

/-- Trial index n here is the paper's n−1. A mesh of width 1/(8k)
has 10k cells, including both tails of length 1/8. -/
def ReverseTarget : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ C H c₁ : ℝ, 0 < C ∧ 0 < H ∧ 0 < c₁ ∧
    ∀ c : ℝ, 0 < c → c ≤ c₁ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ b : ℝ, 0 < b → b ≤ b₀ → ReverseFamily γ c b C H

theorem reverse_fixed {d : ReverseData k c b} (h : ReverseConditions γ C H d)
    (w : Weights k c b) :
    ∃ y, d.update (w,y) = y ∧ ReverseEndpoint γ C b w (d.path (w,y) H) := by
  obtain ⟨hn,hc,hv,hf,_,hs⟩ := h
  obtain ⟨y,hy⟩ := brouwer hc hv hn (fun y => d.update (w,y))
    (hf.comp (continuous_const.prodMk continuous_id))
  exact ⟨y,hy,(hs w y hy).2.2.2⟩

end Glass
