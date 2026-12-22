import Paper.Defs.Euler
import Paper.Basic.Selection

/-! Statements from pp. 2–3. The three Target declarations are propositions, not proofs. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Glass

def GlobalTarget : Prop :=
  ∀ γ L : ℝ, 1 < γ → 0 < L → ∀ a b : State, PhysicalW a → PhysicalW b →
  entropyW γ a < entropyW γ b → ∀ η : ℝ, 0 < η →
  ∃ ε T : ℝ, 0 < ε ∧ 0 < T ∧ ∀ f : Profile, Near L a ε f →
  ∃ w : Path, Admissible γ L T (fun t x => conserved γ (w t x)) ∧
    (∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, PhysicalW (w t x)) ∧
    TimeLip L T w ∧ SliceEq L (w 0) f ∧ SliceEq L (w T) (const b) ∧
    ∀ t ∈ Icc 0 T, tv L (w t) ≤ ENNReal.ofReal η

def FreeTimes (γ L : ℝ) (p : State) (ρ δ : ℝ) : Set ℝ :=
  {T | 0 < T ∧ ∀ f : Profile, Near L p δ f → ∃ q, Reach γ L T p ρ f q}

def FixedTimes (γ L : ℝ) (p : State) (ρ δ : ℝ) (q : State) : Set ℝ :=
  {T | 0 < T ∧ ∀ f : Profile, Near L p δ f → Reach γ L T p ρ f q}

def PairTimes (γ L : ℝ) (p : State) (ρ : ℝ) (a b : State) : Set ℝ :=
  {T | Reach γ L T p ρ (const a) b}

def ComparableMin (s : Set ℝ) (a A R : ℝ) : Prop :=
  ∃ t, IsLeast s t ∧ a * R ≤ t ∧ t ≤ A * R

def LocalTarget : Prop :=
  ∀ γ : ℝ, 1 < γ → ∀ p : State, Physical γ p →
  ∃ c ρ₀ C₀ a A : ℝ, 0 < c ∧ 0 < ρ₀ ∧ 0 < C₀ ∧ 0 < a ∧ 0 < A ∧
  ∀ L ρ δ : ℝ, 0 < L → 0 < ρ → ρ ≤ ρ₀ → 0 < δ → δ ≤ c * ρ →
  ComparableMin (FreeTimes γ L p ρ δ) a A (L * (1 + δ / ρ^3)) ∧
  (∀ q : State, Physical γ q → ‖q-p‖ ≤ c * ρ → C₀ * δ ≤ entropy γ q - entropy γ p →
    ComparableMin (FixedTimes γ L p ρ δ q) a A
      (L * (1 + (entropy γ q - entropy γ p) / ρ^3))) ∧
  (∀ u v : State, Physical γ u → Physical γ v → u ≠ v →
    ‖u-p‖ ≤ c * ρ → ‖v-p‖ ≤ c * ρ →
    ((PairTimes γ L p ρ u v).Nonempty ↔ 0 ≤ entropy γ v - entropy γ u) ∧
    (0 ≤ entropy γ v - entropy γ u → ComparableMin (PairTimes γ L p ρ u v) a A
      (L * (1 + (entropy γ v - entropy γ u) / ρ^3)))) ∧
  ¬ ∃ T : ℝ, 0 < T ∧ ∀ u v : State, Physical γ u → Physical γ v →
    ‖u-p‖ ≤ δ → ‖v-p‖ ≤ δ → T ∈ PairTimes γ L p ρ u v

def TerminationTarget : Prop :=
  ∀ γ : ℝ, 1 < γ → ∀ K : Set State, IsCompact K → K ⊆ {p | Physical γ p} →
  ∃ c₀ C b₀ : ℝ, 0 < c₀ ∧ 0 < C ∧ 0 < b₀ ∧
  ∀ p ∈ K, ∀ L b : ℝ, 0 < L → 0 < b → b ≤ b₀ →
  ∀ j : ℕ, 1 ≤ j → j * b^2 ≤ c₀ → ∀ f : Profile, Near L p (c₀*j*b^3) f →
  ∃ T : ℝ, 0 < T ∧ T ≤ C*j*L ∧ ∃ q : State, Physical γ q ∧
    ∃ U : Path, Admissible γ L T U ∧ Budget L T p (C*b) U ∧
      SliceEq L (U 0) f ∧ SliceEq L (U T) (const q) ∧
      ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, |entropy γ (U t x) - entropy γ p| ≤ C*j*b^3

theorem budget_mono {L T r ρ : ℝ} {p : State} {U : Path}
    (h : Budget L T p r U) (hr : r ≤ ρ) : Budget L T p ρ U :=
  ⟨h.1, fun t ht => ⟨(h.2 t ht).1, (h.2 t ht).2.trans (ENNReal.ofReal_le_ofReal hr)⟩⟩

/-- Reduction in §2.2, retaining the datum-dependent arrival time.
The waiting/extension lemma is a separate obligation. -/
theorem free_arrival_of_termination (term : TerminationTarget)
    {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ c ρ₀ A : ℝ, 0 < c ∧ 0 < ρ₀ ∧ 0 < A ∧
    ∀ L ρ δ : ℝ, 0 < L → 0 < ρ → ρ ≤ ρ₀ → 0 < δ → δ ≤ c * ρ →
    ∀ f, Near L p δ f → ∃ T q, Reach γ L T p ρ f q ∧ T ≤ A * (L * (1 + δ / ρ^3)) := by
  obtain ⟨c₀,C,b₀,hc,hC,hb,step⟩ :=
    term γ hg {p} isCompact_singleton (singleton_subset_iff.mpr hp)
  obtain ⟨c,r,A,hc',hr,hA,choose⟩ := selection hc hC b₀ hb
  refine ⟨c,r,A,hc',hr,hA,?_⟩
  intro L ρ δ hL hρ hρ' hd hd' f hf
  obtain ⟨j,b,hj,hb',hbr,hjb,he,hsize,hcost⟩ := choose ρ δ hρ hρ' hd hd'
  rw [he] at hf
  obtain ⟨T,hT,hmax,q,hq,U,hu,hbudget,hi,hf',_⟩ :=
    step p (mem_singleton p) L b hL hb' hbr j hj hjb f hf
  refine ⟨T,q,⟨hT,hq,U,hu,budget_mono hbudget hsize,hi,hf'⟩,hmax.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right hcost hL.le).trans_eq (by ring)

end Glass
