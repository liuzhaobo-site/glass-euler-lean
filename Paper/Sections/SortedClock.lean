import Paper.Sections.SortedRaw
import Paper.Sections.SortAgreement
import Paper.Sections.DyadicCosts

/-! §§8.5 and 9.1. The motion determines both the update times and
the next-generation costs. Only the original slot index is permuted. -/
noncomputable section
open Set Real MeasureTheory
open scoped Classical
namespace Glass.LeafTable

variable {H γ c b : ℝ} {N n : ℕ} {κ : Type} [Fintype κ] {H₀ φ : ℝ → ℝ}
    {σ : Order H N n} {F : Run H N n κ} {x : Branch c b σ} {e : DyadicLabel N n ↪ κ}
    {τ : Fin (count H N n) → ℝ}

def finish (H₀ φ : ℝ → ℝ) (e : DyadicLabel N n ↪ κ)
    (σ : Order H N n) (F : Run H N n κ) (x : Branch c b σ)
    (τ : Fin (count H N n) → ℝ) : Run H N n κ :=
  complete σ F τ (costTable H₀ φ e F x.val.1.val)

omit [Fintype κ] in
theorem finish_timing (ht : Timed e F.d.X τ) :
    SortedTiming e σ (finish H₀ φ e σ F x τ) := by
  constructor
  · change Timed e F.d.X ((τ ∘ σ) ∘ σ.symm)
    simpa [Function.comp_def] using ht
  · intro l
    change site H N n (σ (σ.symm l)) = _
    rw [Equiv.apply_symm_apply]

omit [Fintype κ] in
theorem finish_cost :
    RealCosts (finish H₀ φ e σ F x τ) H₀ φ (DyadicLabel.indices e)
      (costs H₀ φ e F x.val.1.val) ∧
      (finish H₀ φ e σ F x τ).W 0 = x.val.1.val :=
  withCosts_real (H₀ := H₀) (φ := φ) (e := e) (F := F) (W := x.val.1.val)

theorem finish_valid (hN : 0 < N) (hw : meshWidth 0 N ≤ 1/16)
    (hφ : IsLeafKernel φ) (hr : Raw γ e σ F x) (ht : Timed e F.d.X τ) :
    (finish H₀ φ e σ F x τ).Valid γ (reference γ) c b := by
  apply hr.valid hN hw ht
  intro j i
  exact costs_nonneg (H₀ := H₀) (F := F) (e := e) hN hφ (fun u => (x.val.1.property.1 u).1) j.val i

theorem clock_on_branch (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ : Type} [Fintype κ] {N n : ℕ} {σ : Order H N n} {e : DyadicLabel N n ↪ κ}
      {F : Branch c b σ → Run H N n κ},
    0 < N → (∀ x, Raw γ e σ (F x) x) → Varies σ e F →
    ∃ τ : Branch c b σ → Fin (count H N n) → ℝ,
      (∀ x, Timed e (F x).d.X (τ x)) ∧
      TrialRun.Regular (fun x => finish H₀ φ e σ (F x) x (τ x)) (preSlots (slots H N n) σ) := by
  obtain ⟨ε,hε,hd⟩ := raw_drift hg hH
  refine ⟨ε,hε,?_⟩
  intro b hb c h κ _ N n σ e F hN hr hv
  have hvel := fun x => hd b hb c h (hr x)
  obtain ⟨τ,hτ,ht⟩ := times hH hN e (fun x => (F x).d.X) hv.right
    (fun x => (hr x).right) hvel
  have hW : Continuous (fun x : Branch c b σ => x.val.1.val) :=
    continuous_subtype_val.comp continuous_subtype_val.fst
  exact ⟨τ,ht,hv.regular (by linarith : 0 ≤ H) hτ
    (costTable_continuous hH hN hc hφ e F _ hW hv.left hv.mass hv.right
      (fun x => (hr x).right) hvel)⟩

end Glass.LeafTable

