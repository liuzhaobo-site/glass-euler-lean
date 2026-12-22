import Paper.Sections.StopLength
import Paper.Sections.Restore
import Paper.Sections.Control

open Set
namespace Glass

/-- Reducing P23 to one interval and one reference state for each γ retains
uniform constants over the original compact set. -/
theorem termination_from_unit (term : UnitTermination) : TerminationTarget := by
  intro γ hg K hK hk
  obtain ⟨c,C,b₀,hc,hC,hb₀,hs⟩ := term γ hg
  obtain ⟨D,hd,hD⟩ := normalize_uniform hg hK (fun _ h => hk h)
  refine ⟨min c (c/D),max C (D*C),b₀,lt_min hc (div_pos hc hd),
    hC.trans_le (le_max_left _ _),hb₀,?_⟩
  intro p hp L b hL
  have hp' : Physical γ p := hk hp
  obtain ⟨ht,_,hl⟩ := hD p hp
  have hz := stop_length hs hL
  rw [← normalized_eq hg hp'] at hz
  exact stop_restore (p := p) (z := unitShift γ p) hg hp' hL hc hC
    (div_pos (one_pos.trans hg) hp'.1) (inv_pos.mpr hp'.2) hd ht hl hz b

theorem termination_iff_unit : TerminationTarget ↔ UnitTermination := by
  refine ⟨?_,termination_from_unit⟩
  intro term γ hg
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨c,C,b₀,hc,hC,hb₀,h⟩ := term γ hg {reference γ} isCompact_singleton
    (singleton_subset_iff.mpr hp)
  exact ⟨c,C,b₀,hc,hC,hb₀,fun b => h _ (mem_singleton _) 1 b one_pos⟩

theorem all_from_unit (term : UnitTermination) :
    TerminationTarget ∧ LocalTarget ∧ GlobalTarget := by
  have h := termination_from_unit term
  exact ⟨h,local_from_termination h,global_from_termination h⟩

end Glass
