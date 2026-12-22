import Next.RowTests
import Next.RowRegular
import Next.ClipTarget
import Next.PairRateBound

/-! §§7.3,8.4. Common modulus for all three chosen rows of (7.6). -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H c b : ℝ} {N n : ℕ} {σ : Order H N n}
    {H₀ : ℝ → ℝ} {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

theorem send_change {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {P : CrossingBook ι κ ν} {M M' : Labels ι κ ν → GasMatrix}
    (hw : FullSplit P.w) {ε : ℝ} (hm : ∀ i, ‖M i - M' i‖ ≤ ε) :
    ‖sumColumn M P.send - sumColumn M' P.send‖ ≤ ε := by
  unfold CrossingBook.send
  rw [send_column,send_column,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, P.w i * ε := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hw.1 i)]
      exact mul_le_mul_of_nonneg_left (hm _) (hw.1 i)
    _ = ε := by rw [← Finset.sum_mul,hw.2,one_mul]

theorem chosen_change {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (P : CrossingBook (Fin (count H N n)) (TrialLabels H N n) (Fin (10*N))),
      FullSplit P.w → ∀ w w' : ℝ, ∀ q q' v v' : FieldLabel H N n → ℝ,
      ∀ R R' M M' : FieldLabel H N n → GasMatrix,
      ∀ U U' : Fin (count H N n) → Fin (10*N) → GasMatrix,
      RowTests h P M → RowTests h P M' →
      (∀ i j, ‖mixB w' q' v' R' i j‖ ≤ B) →
      ∀ ε : ℝ, 0 ≤ ε → (∀ i, ‖M i - M' i‖ ≤ ε) →
      (∀ i j, ‖mixB w q v R i j - mixB w' q' v' R' i j‖ ≤ ε) →
      (∀ l r, ‖U l r - U' l r‖ ≤ ε) →
      PairsClose (chosenPairs P w q v R M U) (chosenPairs P w' q' v' R' M' U') (K*ε) := by
  obtain ⟨K,hK,hk⟩ := rowChoice_lip hh (B := 2*B) (by positivity)
  refine ⟨K*4,by positivity,?_⟩
  intro P hp w w' q q' v v' R R' M M' U U' hr hs hb ε he hm ht hu
  have he' : ε ≤ 4*ε := by linarith
  have cm i := (hm i).trans he'
  have co := (send_change (P := P) hp hm).trans he'
  have tb i j : ‖mixB w' q' v' R' i j‖ ≤ 2*B := (hb i j).trans (by linarith)
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  rw [mul_assoc]
  refine ⟨?_,?_,?_⟩
  · intro l i
    exact hk (hr.flag l i) (hr.ad l i) (hs.ad l i) (tb (la l) (ld i))
      (cm _) co (cm _) (cm _) ((ht _ _).trans he')
  · intro l r
    refine hk h0 (hr.ak l r) (hs.ak l r)
      ((clipTarget_bound _ (U' l r)).trans (mul_le_mul_of_nonneg_left (hb (la l) (lk r))
        (by norm_num))) (cm _) co co (cm _) ?_
    refine (clipTarget_lip _ _ _ _).trans ?_
    linarith only [ht (la l) (lk r),hu l r]
  · intro r i
    exact hk h0 (hr.kd r i) (hs.kd r i) (tb (lk r) (ld i))
      (cm _) (cm _) (cm _) (cm _) ((ht _ _).trans he')


theorem chosen_zero (P : CrossingBook (Fin (count H N n)) (TrialLabels H N n) (Fin (10*N)))
    (q v : FieldLabel H N n → ℝ) (R M : FieldLabel H N n → GasMatrix)
    (U : Fin (count H N n) → Fin (10*N) → GasMatrix) :
    chosenPairs P 0 q v R M U = CellPairs.zero := by
  simp [chosenPairs,CellPairs.zero,mixB,clipBall]
  exact ⟨rfl,rfl,rfl⟩

theorem chosen_bound {h : ℝ} (hh : 0 < h) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (P : CrossingBook (Fin (count H N n)) (TrialLabels H N n) (Fin (10*N))),
      FullSplit P.w → ∀ w : ℝ, ∀ q v : FieldLabel H N n → ℝ,
      ∀ R M : FieldLabel H N n → GasMatrix,
      ∀ U : Fin (count H N n) → Fin (10*N) → GasMatrix,
      RowTests h P M → ∀ ε : ℝ, 0 ≤ ε →
      (∀ i j, ‖mixB w q v R i j‖ ≤ ε) →
      PairsClose (chosenPairs P w q v R M U) CellPairs.zero (K*ε) := by
  obtain ⟨K,hK,hk⟩ := chosen_change (H := H) (N := N) (n := n) hh (B := 0) le_rfl
  refine ⟨K,hK,?_⟩
  intro P hp w q v R M U hr ε he ht
  have hz (i j) : mixB 0 q v R i j = 0 := by simp [mixB]
  rw [← chosen_zero P q v R M U]
  exact hk P hp w 0 q q v v R R M M U U hr hr (fun i j => by simp [hz])
    ε he (fun _ => by simpa only [sub_self,norm_zero] using he)
    (fun i j => by rw [hz,sub_zero]; exact ht i j)
    (fun _ _ => by simpa only [sub_self,norm_zero] using he)

end Glass.LeafTable
