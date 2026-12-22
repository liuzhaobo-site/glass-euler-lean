import Next.RightVelocity
import Next.PhysicalRead

/-! §§7–8. Launch membership is constant on each half-open step. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H γ c b : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

def RightLaw (γ : ℝ) (H₀ φ : ℝ → ℝ) (A : MatrixField c b σ) : Prop :=
  ∀ j P p y t v, (A j P p y t v).1.2 =
    rightVelocity γ H₀ φ (meshWidth 0 N) (leftStart σ p) (meshCenter N)
      (principalSet H N n) (TrialLabels.table H N n).time (launchTime j) t v

theorem RightLaw.before (h : RightLaw γ H₀ φ A) : BeforeLaunch H₀ hw A := by
  intro i hi j p y s v hs he
  rw [dCenterCLM_apply]
  unfold sampled sampledField
  rw [h, rightVelocity, ite_eq_right hi, ite_eq_left (hs.1.trans_lt he)]

theorem step_time_iff {κ : Type} {S : Finset κ} (T : LaunchTable H N S)
    (hw' : 0 < meshWidth 0 N) {i : κ} (hi : i ∉ S)
    {j : LaunchBatch H N} {s : ℝ} (hs : s ∈ Ico (launchTime j) (launchEnd j)) :
    launchTime j < T.time i ↔ s < T.time i := by
  refine ⟨fun ht => ?_,fun ht => hs.1.trans_lt ht⟩
  rw [LaunchTable.time,dite_eq_left hi] at ht ⊢
  let k := (T.grid.symm ⟨i,hi⟩).1
  have hj : j.val < k.val := Nat.cast_lt.mp (lt_of_mul_lt_mul_right ht hw'.le)
  exact hs.2.trans_le ((stepEnd_mono H hw' (Nat.succ_le_of_lt hj)).trans_eq (stepEnd_time hw' k))

theorem Solves.right_rate (h : Solves γ H₀ hw A u) (ha : RightLaw γ H₀ φ A)
    (p : Branch c b σ) {s : ℝ} (hs : s ∈ Ico 0 H) :
    (actualRate hw.1 (sampled H₀ hw A) p (u p) s).1.2 =
    rightVelocity γ H₀ φ (meshWidth 0 N) (u p 0).1.1 (meshCenter N)
      (principalSet H N n) (TrialLabels.table H N n).time s s (u p s) := by
  obtain ⟨j,hj⟩ := launchTime_step hw.1 hs
  have he : s < launchEnd j := by
    rw [(launchEnd_spec hw.1 j).1]
    exact lt_min hs.2 hj.2
  rw [actualRate_eq hw.1 (j := j) ⟨hj.1,he⟩,h.initial]
  unfold sampled sampledField
  rw [ha]
  funext i
  unfold rightVelocity
  by_cases hi : i ∈ principalSet H N n
  · rw [ite_eq_left hi,ite_eq_left hi]
    rfl
  · simp only [ite_eq_right hi,step_time_iff (TrialLabels.table H N n) hw.1 hi (j := j) (s := s) ⟨hj.1,he⟩]
    rfl

end Glass.LeafTable

