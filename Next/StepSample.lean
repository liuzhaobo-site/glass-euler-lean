import Next.SampleTail
import Next.SampledRiemann
import Paper.Sections.Characteristics

open Set Real Filter MeasureTheory
open scoped Topology
namespace Glass

noncomputable def sampleGas (γ : ℝ) (p : State) (g : Profile) (n i : ℕ) : State :=
  gasState γ
    (sampleRow (fun x => log (pressure γ (g x))) (log (pressure γ p)) n i)
    (sampleRow (fun x => g x 1) (p 1) n i)
    (sampleRow (fun x => entropy γ (g x)) (entropy γ p) n i)

theorem step_sample {γ ρ : ℝ} {p : State} {f g : Profile} (hg : 1 < γ)
    (hp : Physical γ p) (hr : 0 < ρ) (he : SliceEq 1 f g)
    (hb : ∀ x, Physical γ (g x) ∧ ‖g x-p‖ ≤ ρ)
    (hv : eVariationOn g (Ioo 0 1) ≤ ENNReal.ofReal (2*ρ)) :
    Tendsto (fun n => l1 1 (stepTail g p n) f) atTop (𝓝 0) ∧
    ∀ n, (∀ x ∉ Ioo 0 1, stepTail g p n x = p) ∧
      (∀ x ∈ Ioo 0 1, stepTail g p n x = sampleGas γ p g n (⌊x*((n:ℝ)+1)⌋₊+1)) ∧
      sampleGas γ p g n 0 = p ∧ sampleGas γ p g n (n+2) = p ∧
      (∀ x, Physical γ (stepTail g p n x) ∧ ‖stepTail g p n x-p‖ ≤ ρ) ∧
      eVariationOn (stepTail g p n) univ ≤ ENNReal.ofReal (4*ρ) := by
  constructor
  · have ht := stepTail_limit (f := g) (hv.trans_lt ENNReal.ofReal_lt_top).ne p
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    change (∫ x, ‖stepTail g p n x-g x‖ ∂dx 1) = _
    unfold l1
    apply integral_congr_ae
    unfold SliceEq at he
    filter_upwards [he] with x hx
    rw [hx]
  intro n
  obtain ⟨hamp,hvar⟩ := stepTail_budget hr.le (by positivity)
    (f := g) (p := p) (fun x _ => (hb x).2) hv n
  refine ⟨fun _ h => ite_eq_right h,?_,?_,?_,fun x => ⟨?_,hamp x⟩,?_⟩
  · intro x hx
    rw [stepTail,ite_eq_left hx,sampleGas,sampleRow_at _ _ _ hx,
      sampleRow_at _ _ _ hx,sampleRow_at _ _ _ hx]
    exact (gasState_surj hg (hb _).1).symm
  · simpa only [sampleGas,sampleRow,true_or,ite_true] using gasState_surj hg hp
  · simp only [sampleGas,sampleRow,ite_eq_left (Or.inr (show n+1 < n+2 by omega))]
    exact gasState_surj hg hp
  · unfold stepTail
    split
    · exact (hb _).1
    · exact hp
  · exact hvar.trans (ENNReal.ofReal_le_ofReal (by linarith))

end Glass

