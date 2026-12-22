import Next.TrialState
import Paper.Sections.TrialClip

/-! §8.4. Separate neighbourhoods for the two families of centres, the
signed balances and the mean. The product norm uses the largest block
distance, so clipping the three blocks has a single Lipschitz bound. -/

noncomputable section
open Set Metric
open scoped NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {M B R : ℝ} {A : GasMatrix} {x : State ι κ ν}

def stateBox (M B R : ℝ) (A : GasMatrix) : Set (State ι κ ν) :=
  closedBall 0 M ×ˢ (closedBall 0 B ×ˢ closedBall A R)

theorem mem_stateBox :
    x ∈ stateBox M B R A ↔
      x.1 ∈ closedBall 0 M ∧ x.2.1 ∈ closedBall 0 B ∧ x.2.2 ∈ closedBall A R :=
  Iff.rfl

theorem stateBox_closed (M B R : ℝ) (A : GasMatrix) :
    IsClosed (stateBox (ι := ι) (κ := κ) (ν := ν) M B R A) :=
  isClosed_closedBall.prod (isClosed_closedBall.prod isClosed_closedBall)

theorem stateBox_bounded (M B R : ℝ) (A : GasMatrix) :
    Bornology.IsBounded (stateBox (ι := ι) (κ := κ) (ν := ν) M B R A) :=
  isBounded_closedBall.prod (isBounded_closedBall.prod isBounded_closedBall)

theorem mem_interior_stateBox (hM : x.1 ∈ ball 0 M) (hB : x.2.1 ∈ ball 0 B)
    (hR : x.2.2 ∈ ball A R) :
    x ∈ interior (stateBox M B R A) := by
  rw [stateBox, interior_prod_eq, interior_prod_eq]
  exact ⟨ball_subset_interior_closedBall hM, ball_subset_interior_closedBall hB,
    ball_subset_interior_closedBall hR⟩

def clipBox (M B R : ℝ) (A : GasMatrix) (x : State ι κ ν) : State ι κ ν :=
  (clipState 0 M x.1, clipState 0 B x.2.1, clipState A R x.2.2)

theorem clipBox_mem (hM : 0 ≤ M) (hB : 0 ≤ B) (hR : 0 ≤ R) (x : State ι κ ν) :
    clipBox M B R A x ∈ stateBox M B R A :=
  ⟨clipState_mem hM _, clipState_mem hB _, clipState_mem hR _⟩

theorem clipBox_eq (hx : x ∈ stateBox M B R A) : clipBox M B R A x = x := by
  rw [clipBox, clipState_eq hx.1, clipState_eq hx.2.1, clipState_eq hx.2.2]

private theorem lip_pair {E F : Type} [MetricSpace E] [MetricSpace F]
    {f : E → E} {g : F → F} {K : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith K g) :
    LipschitzWith K (fun x : E × F => (f x.1, g x.2)) := by
  simpa only [mul_one, max_self, Function.comp_def] using
    (hf.comp LipschitzWith.prod_fst).prodMk (hg.comp LipschitzWith.prod_snd)

theorem clipBox_lipschitz (M B R : ℝ) (A : GasMatrix) :
    LipschitzWith 2 (clipBox (ι := ι) (κ := κ) (ν := ν) M B R A) := by
  have hM := clipState_lipschitz (0 : (ι → ℝ) × (κ → ℝ)) M
  have hB := clipState_lipschitz (0 : Labels ι κ ν → ℝ) B
  have hR := clipState_lipschitz A R
  have h := lip_pair hM (lip_pair hB hR)
  exact h

end Glass.LeafTable
