import Paper.Sections.FirstPass

/-! The complete finite-precision implication without an input
hypothesis on the size of any terminal density. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}


theorem reverse_data_of_cells (hg : 1 < γ) (hH : 512 ≤ H) :
    ∃ ε c₁ C : ℝ, 0 < ε ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < C ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {N n : ℕ}
      {J : Finset ι} {tag : CellTag ι N n} {F : MeshInput N n J H c b → MeshRun ι κ ν N n H},
      0 < N → TrialRun.Regular F J →
      (∀ x, (F x).Valid γ (reference γ) c b) →
      (∀ x, FirstPass γ J tag x.1 (F x)) →
      (∀ x, (F x).Seeded J x.2.val tag) →
      TrialContinuous H (fun x => (F x).U) →
      ∃ d : ReverseData N c b, ReverseConditions γ C H d ∧
        ∀ U, FixedTrial d U ↔ ∃ x, SlotFixed F x ∧ U = (F x).U := by
  obtain ⟨ε,C,hε,hC,hr⟩ := reverse_data_of_runs hg hH
  obtain ⟨η,c₁,hη,hc₁,hle,hs⟩ := first_prescribed hg (show reference γ 1 = 0 from rfl) hH
  refine ⟨min ε η,c₁,C,lt_min hε hη,hc₁,hle,hC,?_⟩
  intro b hb c hc ι κ ν _ _ _ N n J tag F hN hreg hv hpass hseed hpath
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb.2
  apply hr b ⟨hb.1,hb₁⟩ c ⟨hc.1,hc.2.trans hle⟩ hreg hv
    (fun x => (hpass x).assigned) hseed hpath
  intro x hfix _ _ _
  exact hs b ⟨hb.1,hb₂⟩ c hc hN (hv x) (hpass x) (hseed x) hfix

end Glass
