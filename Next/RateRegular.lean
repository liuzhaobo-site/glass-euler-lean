import Next.SlicePairs

/-! §§7.3, 8.4. Stability of the signed rate at a fixed cell. Only the
launch weights at the destination are used. -/
noncomputable section
open scoped Classical
open Finset
namespace Glass.LeafTable
set_option backward.isDefEq.respectTransparency false

private theorem atom_abs {ι : Type} [DecidableEq ι] (l i : ι) :
    |atomSplit l i| ≤ 1 := by
  unfold atomSplit
  split <;> simp

private theorem weight_abs {ι κ : Type} [DecidableEq ι] [Fintype κ]
    (e : κ → ι) {y : κ → ℝ} {B : ℝ} (hy : ∀ i, |y i| ≤ B) (a : ι) :
    |sendSplit e y a| ≤ (Fintype.card κ : ℝ) * B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : κ, B := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (atom_abs _ _)).trans (hy i)
    _ = _ := by simp

private theorem label_weight_abs {ι κ ν : Type} [Fintype κ] (P : CrossingBook ι κ ν)
    {B : ℝ} (hy : ∀ i, |P.w i| ≤ B) (a : Labels ι κ ν) :
    |P.send a| ≤ (Fintype.card κ : ℝ) * B :=
  weight_abs ld hy a

private theorem label_atom_abs {ι κ ν : Type} (l i : Labels ι κ ν) :
    |atomSplit l i| ≤ 1 :=
  atom_abs l i

private theorem row_change {ι κ ν : Type} (l b k i : Labels ι κ ν)
    {v : Labels ι κ ν → ℝ} {D V ε : ℝ} {p q : ℝ × ℝ}
    (hv : |v i| ≤ V) (hD : D = 0 ∨ D = 1) (hp : ‖p - q‖ ≤ ε) :
    |rowAllocation (atomSplit l) v (atomSplit b) (atomSplit k) D p.1 p.2 i -
      rowAllocation (atomSplit l) v (atomSplit b) (atomSplit k) D q.1 q.2 i| ≤
      (3 + 2*V)*ε := by
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff] at hp
  let c := atomSplit l i + v i * (1+D) - atomSplit b i * D
  have hc : |c| ≤ 2 + 2*V := by
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul,abs_mul]
    rcases hD with rfl|rfl <;> norm_num <;> linarith [atom_abs l i,atom_abs b i,abs_nonneg (v i)]
  calc
    _ = |c * (p.1 - q.1) + atomSplit k i * (p.2 - q.2)| := by
      unfold rowAllocation c
      congr 1
      ring
    _ ≤ (2 + 2*V)*ε + 1*ε := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hc hp.1 (abs_nonneg _) ((abs_nonneg _).trans hc))
        (mul_le_mul (atom_abs k i) hp.2 (abs_nonneg _) zero_le_one)
    _ = _ := by ring

private theorem sum_change {ι : Type} [Fintype ι] {f g : ι → ℝ} {C : ℝ}
    (h : ∀ i, |f i - g i| ≤ C) :
    |(∑ i, f i) - ∑ i, g i| ≤ (Fintype.card ι : ℝ)*C := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun i _ => h i)).trans_eq (by simp))

private theorem add_change {a b c d A B : ℝ}
    (h : |a-c| ≤ A) (g : |b-d| ≤ B) : |a+b-(c+d)| ≤ A+B := by
  rw [← sub_add_sub_comm]
  exact (abs_add_le _ _).trans (add_le_add h g)

theorem routed_rate_lip (H : ℝ) (N n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (σ : Order H N n) (j : LaunchBatch H N)
      (y : LaunchWeights N (TrialLabels H N n)) (d : Fin (10*N)),
      (∀ i, |y d i| ≤ B) → ∀ (q q' : CellPairs H N n) (ε : ℝ), 0 ≤ ε →
      (∀ l i, ‖q.ad l i - q'.ad l i‖ ≤ ε) →
      (∀ l r, ‖q.ak l r - q'.ak l r‖ ≤ ε) →
      (∀ r i, ‖q.kd r i - q'.kd r i‖ ≤ ε) →
      ‖(routedBook σ j y d q).rate - (routedBook σ j y d q').rate‖ ≤ K*ε := by
  let a : ℝ := Fintype.card (Fin (count H N n))
  let b : ℝ := Fintype.card (TrialLabels H N n)
  let k : ℝ := Fintype.card (Fin (10*N))
  let V := 1 + b*B
  let C := 3 + 2*V
  let K := (a*b + a*k + k*b)*C
  have hK : 0 ≤ K := by unfold K C V a b k; positivity
  refine ⟨K,hK,?_⟩
  intro σ j y d hy q q' ε hε had hak hkd
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK hε)).mpr
  intro z
  rw [Pi.sub_apply,Real.norm_eq_abs]
  let P := routedBook σ j y d q
  let Q := routedBook σ j y d q'
  have hs : |P.send z| ≤ V :=
    (label_weight_abs P hy z).trans (le_add_of_nonneg_left zero_le_one)
  have hf (l i) : P.D l i = 0 ∨ P.D l i = 1 := by
    simp only [P,routedBook,assignedFlag]
    split <;> simp
  have h₁ (l i) : |P.rowAD l i z - Q.rowAD l i z| ≤ C*ε :=
    row_change (la l) (ld i) (lk d) z hs (hf l i) (had l i)
  have h₂ (l r) : |P.rowAK l r z - Q.rowAK l r z| ≤ C*ε :=
    row_change (la l) (lk r) (lk r) z hs (Or.inl rfl) (hak l r)
  have h₃ (r i) : |P.rowKD r i z - Q.rowKD r i z| ≤ C*ε := by
    have ht := (label_atom_abs (ld i) z).trans
      (show (1:ℝ) ≤ V from le_add_of_nonneg_right (by unfold b; positivity))
    exact row_change (la (P.payer r)) (ld i) (lk r) z ht (Or.inl rfl) (hkd r i)
  change |P.rate z - Q.rate z| ≤ K*ε
  unfold CrossingBook.rate
  refine (add_change (add_change (sum_change fun l => sum_change (h₁ l))
    (sum_change fun l => sum_change (h₂ l))) (sum_change fun r => sum_change (h₃ r))).trans_eq ?_
  change a*(b*(C*ε)) + a*(k*(C*ε)) + k*(b*(C*ε)) = (a*b + a*k + k*b)*C*ε
  ring

variable {H : ℝ} {N n : ℕ}

theorem routed_rate_continuous {X : Type*} [TopologicalSpace X]
    (σ : Order H N n) (j : LaunchBatch H N) (d : Fin (10*N))
    {y : X → LaunchWeights N (TrialLabels H N n)} {q : X → CellPairs H N n}
    (hy : ∀ i, Continuous (fun x => y x d i))
    (had : ∀ l i, Continuous (fun x => (q x).ad l i))
    (hak : ∀ l r, Continuous (fun x => (q x).ak l r))
    (hkd : ∀ r i, Continuous (fun x => (q x).kd r i)) :
    Continuous (fun x => (routedBook σ j (y x) d (q x)).rate) := by
  apply continuous_pi
  intro z
  have hs : Continuous (fun x => (routedBook σ j (y x) d (q x)).send z) :=
    continuous_finsetSum _ fun i _ => (hy i).mul continuous_const
  simp only [CrossingBook.rate,CrossingBook.rowAD,CrossingBook.rowAK,CrossingBook.rowKD,
    rowAllocation,routedBook]
  simp only [routedBook] at hs
  refine Continuous.add (Continuous.add (continuous_finsetSum _ fun l _ =>
    continuous_finsetSum _ fun i _ => ?_) (continuous_finsetSum _ fun l _ =>
    continuous_finsetSum _ fun r _ => ?_)) (continuous_finsetSum _ fun r _ =>
    continuous_finsetSum _ fun i _ => ?_)
  · have h := had l i
    exact (((continuous_const.mul h.fst).add
      (hs.mul (continuous_const.mul h.fst))).sub
      (continuous_const.mul (continuous_const.mul h.fst))).add (continuous_const.mul h.snd)
  · have h := hak l r
    exact (((continuous_const.mul h.fst).add
      (hs.mul (continuous_const.mul h.fst))).sub
      (continuous_const.mul (continuous_const.mul h.fst))).add (continuous_const.mul h.snd)
  · have h := hkd r i
    exact (((continuous_const.mul h.fst).add
      (continuous_const.mul (continuous_const.mul h.fst))).sub
      (continuous_const.mul (continuous_const.mul h.fst))).add (continuous_const.mul h.snd)

end Glass.LeafTable
