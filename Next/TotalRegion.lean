import Next.BalanceRetraction
import Next.TrialState
import Paper.Sections.TrialClip

/-! §8.4. Keep the sum of positive masses small, allowing signed deficits. -/

noncomputable section
open Set Metric
open scoped NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {M B R : ℝ} {A : GasMatrix} {x : State ι κ ν}

def totalRegion (M B R : ℝ) (A : GasMatrix) : Set (State ι κ ν) :=
  closedBall 0 M ×ˢ ({m | positiveTotal m ≤ B} ×ˢ closedBall A R)

theorem mem_totalRegion :
    x ∈ totalRegion M B R A ↔
      x.1 ∈ closedBall 0 M ∧ x.2.1 ∈ {m | positiveTotal m ≤ B} ∧ x.2.2 ∈ closedBall A R :=
  Iff.rfl

theorem totalRegion_closed (M B R : ℝ) (A : GasMatrix) :
    IsClosed (totalRegion (ι := ι) (κ := κ) (ν := ν) M B R A) :=
  isClosed_closedBall.prod ((isClosed_le positiveTotal_continuous continuous_const).prod isClosed_closedBall)

theorem mem_interior_totalRegion (hM : x.1 ∈ ball 0 M) (hB : positiveTotal x.2.1 < B)
    (hR : x.2.2 ∈ ball A R) :
    x ∈ interior (totalRegion M B R A) := by
  rw [totalRegion, interior_prod_eq, interior_prod_eq]
  refine ⟨ball_subset_interior_closedBall hM, ?_,ball_subset_interior_closedBall hR⟩
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset ((isOpen_lt positiveTotal_continuous continuous_const).mem_nhds hB)
    (fun m h => (show positiveTotal m < B from h).le)

def capState (M B R : ℝ) (A : GasMatrix) (x : State ι κ ν) : State ι κ ν :=
  (clipState 0 M x.1, retractBalance B x.2.1, clipState A R x.2.2)

theorem capState_mem (hM : 0 ≤ M) (hB : 0 < B) (hR : 0 ≤ R) (x : State ι κ ν) :
    capState M B R A x ∈ totalRegion M B R A :=
  ⟨clipState_mem hM _, retractBalance_mem hB _, clipState_mem hR _⟩

theorem capState_eq (hB : 0 < B) (hx : x ∈ totalRegion M B R A) : capState M B R A x = x := by
  rw [capState, clipState_eq hx.1, retractBalance_eq hB hx.2.1, clipState_eq hx.2.2]

theorem capState_lip (M : ℝ) (hB : 0 < B) (R : ℝ) (A : GasMatrix) :
    ∃ K, LipschitzWith K (capState (ι:=ι) (κ:=κ) (ν:=ν) M B R A) := by
  have hM := clipState_lipschitz (0 : (ι → ℝ) × (κ → ℝ)) M
  have hm := retractBalance_lipschitz (ι := Labels ι κ ν) hB
  have hR := clipState_lipschitz A R
  have hc : LipschitzWith 1 (fun x : State ι κ ν => x.1) := LipschitzWith.prod_fst
  have hd : LipschitzWith 1 (fun x : State ι κ ν => x.2) := LipschitzWith.prod_snd
  exact ⟨_,(hM.comp hc).prodMk ((hm.comp (LipschitzWith.prod_fst.comp hd)).prodMk
    (hR.comp (LipschitzWith.prod_snd.comp hd)))⟩

end Glass.LeafTable
