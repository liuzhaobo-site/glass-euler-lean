import Paper.Sections.Tensor
import Paper.Sections.TimeTest
import Paper.Sections.Obstruction
import Paper.Main

open MeasureTheory Set Filter
open scoped ContDiff
namespace Glass

theorem entropy_endpoints {γ L T : ℝ} {U : Path}
    (hg : 1 < γ) (hT : 0 < T) (hu : Admissible γ L T U)
    (hc : TimeContinuous L T U) (ψ : ℝ → ℝ) (hp : ContDiff ℝ ∞ ψ)
    (hpc : HasCompactSupport ψ) (hps : tsupport ψ ⊆ Ioo 0 L) (hpn : ∀ x, 0 ≤ ψ x) :
    (∫ x, entropy γ (U 0 x) * ψ x ∂dx L) ≤ ∫ x, entropy γ (U T x) * ψ x ∂dx L :=
  time_test hT (moment_continuous hg hu hc hp.continuous hpc)
    (fun θ => tensor_test hg hu hc ψ θ hp hpc hps hpn)

theorem entropy_trace {γ L : ℝ} {u : State} {f : Profile}
    (hf : SliceEq L f (const u)) (ψ : ℝ → ℝ) :
    (∫ x, entropy γ (f x) * ψ x ∂dx L) = entropy γ u * (∫ x, ψ x ∂dx L) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  exact congrArg (fun v => entropy γ v * ψ x) hx

/-- The negative direction of Theorem 2.2 for any two constant endpoints,
without a smallness condition. -/
theorem reach_entropy {γ L T ρ : ℝ} {p u v : State}
    (hg : 1 < γ) (hL : 0 < L) (h : Reach γ L T p ρ (const u) v) :
    entropy γ u ≤ entropy γ v := by
  obtain ⟨hT,_,U,hu,hb,hi,hf⟩ := h
  obtain ⟨ψ,hp,hpc,hps,hpn,hpos⟩ := exists_spatial_test hL
  have he := entropy_endpoints hg hT hu hb.1 ψ hp hpc hps hpn
  rw [entropy_trace hi, entropy_trace hf] at he
  exact le_of_mul_le_mul_right he hpos

/-- The last sentence of Theorem 2.2, for every positive radius. -/
theorem noUniversalTarget {γ L ρ δ : ℝ} {p : State}
    (hg : 1 < γ) (hL : 0 < L) (hp : Physical γ p) (hd : 0 < δ) :
    ¬ ∃ T : ℝ, 0 < T ∧ ∀ u v : State, Physical γ u → Physical γ v →
      ‖u-p‖ ≤ δ → ‖v-p‖ ≤ δ → T ∈ PairTimes γ L p ρ u v :=
  no_universal_time hg hp hd (fun _ _ _ _ _ h => reach_entropy hg hL h)

theorem unreachable_lower_entropy {γ L ρ δ : ℝ} {p : State}
    (hg : 1 < γ) (hL : 0 < L) (hp : Physical γ p) (hd : 0 < δ) :
    ∃ v : State, Physical γ v ∧ ‖v-p‖ < δ ∧ entropy γ v < entropy γ p ∧
      PairTimes γ L p ρ p v = ∅ := by
  obtain ⟨v,hv,hdist,hlt,_⟩ := lower_entropy_near hg hp hd
  exact ⟨v,hv,hdist,hlt, Set.eq_empty_of_forall_notMem
    (fun _ h => hlt.not_ge (reach_entropy hg hL h))⟩

end Glass
