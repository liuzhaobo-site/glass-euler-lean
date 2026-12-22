import Paper.Sections.TrialUpdate
import Paper.Sections.ReverseTarget

/-! §§8.5,9.1. Brouwer for the actual three simultaneous updates.
No end-state cell inequality is needed to get the fixed point. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α]
    {J : Finset ι} {n N : ℕ} {c b : ℝ}

abbrev SlotInput (N : ℕ) (J : Finset ι) (n : ℕ) (α : Type) [Fintype α] (H c b : ℝ) :=
  Weights N c b × ↥(slotDomain J n α H c b)

variable (F : SlotInput N J n α H c b → TrialRun ι κ ν α n H)

def SlotFixed (x : SlotInput N J n α H c b) : Prop := (F x).update J c b = x.2.val

theorem run_fixed (hg : 1 < γ) (hp : p 1 = 0) (hH : 2 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α]
      {n N : ℕ} {J : Finset ι} {F : SlotInput N J n α H c b → TrialRun ι κ ν α n H},
      TrialRun.Regular F J → (∀ x, (F x).Valid γ p c b) →
      (∀ x, (F x).Initial J x.2.val) →
      ∀ W : Weights N c b, ∃ z : ↥(slotDomain J n α H c b),
        let G := F (W,z)
        SlotFixed F (W,z) ∧ (∀ l, G.a.X l (G.τ l) = G.y l) ∧
        (∀ l ∈ J, G.a.m l 0 = compUpdate G.P H l) ∧
        z.val.2 = targetUpdate G.W c b := by
  obtain ⟨ε,hε,hu⟩ := trial_update hg hp hH
  refine ⟨ε,hε,?_⟩
  intro b hb c hc ι κ ν α _ _ _ _ n N J F hr hv hi W
  obtain ⟨hf,hm⟩ := hu b hb c hc hr hv
  obtain ⟨hc',hv',hn⟩ := slot_spec J n α (by linarith : 0 ≤ H) hb.1 c
  let g : ↥(slotDomain J n α H c b) → ↥(slotDomain J n α H c b) :=
    fun z => ⟨(F (W,z)).update J c b,hm (W,z)⟩
  have hg' : Continuous g := (hf.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  obtain ⟨z,hz⟩ := brouwer hc' hv' hn g hg'
  have hfix : (F (W,z)).update J c b = z.val := congrArg Subtype.val hz
  exact ⟨z,hfix,(F (W,z)).fixed z.val (hi (W,z)) hfix⟩

end Glass
