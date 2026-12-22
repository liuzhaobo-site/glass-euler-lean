import Next.CarrierGain
import Next.SolverMass

open Finset Set MeasureTheory
namespace Glass

theorem solver_gain {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∃ solve : (ℝ × ℝ × ℝ) → WaveEvent → WaveEvent.Result,
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {L R : ℕ → Finset ι}
      (H : MeetingOrder ι N L R) (w : ι → ℝ) (p : ℕ → ℝ × ℝ × ℝ) (b : ℕ → WaveEvent),
    (∀ i, 0 ≤ w i) → H.stock w 0 ≤ ε →
    (∀ k < N, p k ∈ K ∧ (L k).Nonempty ∧ (R k).Nonempty ∧
      (b k).leftSize ≤ ∑ i ∈ L k, w i ∧ (b k).rightSize ≤ ∑ i ∈ R k, w i ∧
      (∑ i ∈ Finset.univ.filter (fun i => H.born i = k+1), w i) ≤
        WaveEvent.charge (solve (p k) (b k)) (b k)) →
    (∀ k < N, WaveEvent.Solves γ C (p k) (b k) (solve (p k) (b k))) ∧
    ∀ {X T W B : ℝ} {f g : Profile} {P : EntropyRows}
      {E : Bool → P.Edge → Finset ι},
      P.Carries H E → (∀ d i, P.linkMass d i = ∑ a ∈ E d i, w a) →
      P.Valid γ T W B →
      (∀ᵐ y ∂dx 1, P.changeS y = entropy γ (g (X*y)) - entropy γ (f (X*y))) →
      RecordedGain γ X (2*H.moving w 0) T W B f g := by
  obtain ⟨ε,C,hε,hC,solve,hs⟩ := solver_mass hg hK
  refine ⟨ε,C,hε,hC,solve,?_⟩
  intro ι _ _ N L R H w p b hw he h
  obtain ⟨hv,hbudget⟩ := hs H w p b hw he h
  refine ⟨hv,?_⟩
  intro X T W B f g P E ha hm hp hz
  refine carrier_gain w hw ha hm ?_ hp hz
  linarith only [(hbudget N le_rfl).2.1, (H.moving_le w hw N).2]

end Glass
