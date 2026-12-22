import Next.ReverseMatchLimit

/-! §6.2. Restrict both trials to the indices selected by reverse compactness.
The forward modulus and each test-dependent entropy error follow these indices. -/
open MeasureTheory Set Filter Metric
namespace Glass

variable {γ T H ρ δ : ℝ} {f : Profile} {F R : ℕ → Path} {σ : ℕ → ℕ}

theorem ForwardApprox.subseq (hf : ForwardApprox γ T f F) (hσ : StrictMono σ) :
    ForwardApprox γ T f (F ∘ σ) := by
  obtain ⟨hinit,hm,⟨C,a,ha,hmod⟩,hweak,hent⟩ := hf
  have hs := hσ.tendsto_atTop
  refine ⟨hinit.comp hs,fun j => hm (σ j),
    ⟨C,a ∘ σ,ha.comp hs,fun j => hmod (σ j)⟩,
    fun i φ hφ => (hweak i φ hφ).comp hs,?_⟩
  intro φ hφ hn
  obtain ⟨e,he,hbound⟩ := hent φ hφ hn
  exact ⟨e ∘ σ,he.comp hs,fun j => hbound (σ j)⟩

theorem match_trials_subseq (hg : 1 < γ) (ht : 0 < T) (hh : 0 < H) (hr : 0 < ρ)
    (hc : closedBall (reference γ) ρ ⊆ {u | Physical γ u}) (hi : Integrable f (dx 1))
    (hf : ForwardApprox γ T f F)
    (hp : ∀ n, TrialPair γ T H ρ δ (reference γ) (F n) (R n))
    (hl : ∃ (W : Path) (σ : ℕ → ℕ), StrictMono σ ∧ TimeContinuous 1 H W ∧
      Admissible γ 1 H (fun t => W (H-t)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 H, l1 1 (R (σ j) t) (W t) < ε) :
    Matched γ 1 T H ρ δ (reference γ) f := by
  obtain ⟨W,σ,hσ,hW,hw,hlim⟩ := hl
  exact matched_of_reverse_limit (R := R ∘ σ) hg ht hh hr hc hi (hf.subseq hσ)
    (fun j => hp (σ j)) W hw hW hlim

end Glass
