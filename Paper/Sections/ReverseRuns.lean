import Paper.Sections.RunEndpoint
import Paper.Sections.RunFixed
import Paper.Sections.Seeded
import Paper.Sections.EuclideanTrial

/-! §§6–9. The finite-precision part of Lemma 6.1. The remaining
cell inequality is asked only after all three updates are fixed. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}


theorem reverse_data_of_runs (hg : 1 < γ) (hH : 512 ≤ H) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α]
      {n N : ℕ} {J : Finset ι} {F : SlotInput N J n α H c b → TrialRun ι κ ν α n H}
      {tag : Fin n → α → ι},
      TrialRun.Regular F J →
      (∀ x, (F x).Valid γ (reference γ) c b) →
      (∀ x, Assigned (F x) J) →
      (∀ x, (F x).Seeded J x.2.val tag) →
      TrialContinuous H (fun x => (F x).U) →
      (∀ x, SlotFixed F x →
        (∀ l, (F x).a.X l ((F x).τ l) = (F x).y l) →
        (∀ l ∈ J, (F x).a.m l 0 = compUpdate (F x).P H l) →
        (∀ j i, (F x).a.m (tag j i) 0 =
          scaledTarget ((F x).W j) (generationMass c b j.val) i) →
        Prescribed (F x) x.1) →
      ∃ d : ReverseData N c b, ReverseConditions γ C H d ∧
        ∀ U, FixedTrial d U ↔ ∃ x, SlotFixed F x ∧ U = (F x).U := by
  obtain ⟨ε,C,hε,hC,he⟩ := run_endpoint hg hH
  have hz : reference γ 1 = 0 := rfl
  obtain ⟨η,hη,hu⟩ := trial_update hg hz (by linarith : 2 ≤ H)
  refine ⟨min ε η,C,lt_min hε hη,hC,?_⟩
  intro b hb c hc ι κ ν α _ _ _ _ n N J F tag hr hv ha hi hp hw
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb.2
  obtain ⟨hcont,hmem⟩ := hu b ⟨hb.1,h₂⟩ c hc hr hv
  obtain ⟨hK,hv',hn⟩ := slot_spec J n α (by linarith : 0 ≤ H) hb.1 c
  let f : SlotInput N J n α H c b → ↥(slotDomain J n α H c b) :=
    fun x => ⟨(F x).update J c b,hmem x⟩
  have hf : Continuous f := hcont.subtype_mk _
  have hs : ∀ W z, f (W,z) = z →
      SliceEq 1 ((F (W,z)).U 0) (const (reference γ)) ∧
      Budget 1 H (reference γ) (C*b) (F (W,z)).U ∧
      EntropyBudget γ 1 H (reference γ) (C*b^3) (F (W,z)).U ∧
      ReverseEndpoint γ C b W ((F (W,z)).U H) := by
    intro W z h
    have hh : (F (W,z)).update J c b = z.val := congrArg Subtype.val h
    have hstart := (hi (W,z)).initial
    obtain ⟨ht,hm,_⟩ := (F (W,z)).fixed z.val hstart hh
    exact he b ⟨hb.1,h₁⟩ c hc (hv _) (ha _) hstart hh (hp.1 _)
      (hw (W,z) hh ht hm ((hi (W,z)).realized hh))
  obtain ⟨d,hd,heq⟩ := euclidean_trial f (fun x => (F x).U) hn hK hv' hf hp hs
  refine ⟨d,hd,fun U => (heq U).trans ?_⟩
  constructor
  · rintro ⟨W,z,hz',hU⟩
    exact ⟨(W,z),congrArg Subtype.val hz',hU⟩
  rintro ⟨⟨W,z⟩,hz',hU⟩
  exact ⟨W,z,Subtype.ext hz',hU⟩

end Glass
