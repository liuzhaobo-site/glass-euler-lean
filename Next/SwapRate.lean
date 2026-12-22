import Next.SlicePairs
import Paper.Sections.SortTerminal

/-! §§7.3,8.4. Labelwise rate covariance, including the stationary
contribution and the charge paid by the compensating label. -/
noncomputable section
open scoped Classical
namespace Glass.LeafTable

variable {H : ℝ} {N n : ℕ}

def swapPairs (π : Order H N n) (q : CellPairs H N n) : CellPairs H N n :=
  ⟨fun l => q.ad (π l),fun l => q.ak (π l),q.kd⟩

theorem swap_flag (σ ρ : Order H N n) (l : Fin (count H N n)) (i : TrialLabels H N n) :
    assignedFlag (sortedTag ρ) (DyadicLabel.indices (TrialLabels.embed H N n)) l i =
      assignedFlag (sortedTag σ) (DyadicLabel.indices (TrialLabels.embed H N n))
        (relabel σ ρ l) i := by
  simp only [assignedFlag,sortedTag,relabel,Equiv.trans_apply,
    Equiv.symm_apply_eq,Equiv.apply_symm_apply]

theorem swap_rate (σ ρ : Order H N n) (j : LaunchBatch H N)
    (y : LaunchWeights N (TrialLabels H N n)) (d : Fin (10*N)) (q : CellPairs H N n)
    (i : FieldLabel H N n) :
    (routedBook ρ j y d (swapPairs (relabel σ ρ) q)).rate i =
      (routedBook σ j y d q).rate (swapLabel _ _ (relabel σ ρ) i) := by
  let π := relabel σ ρ
  let P := routedBook σ j y d q
  let Q := routedBook ρ j y d (swapPairs π q)
  have hD (l i) : Q.D l i = P.D (π l) i := swap_flag σ ρ l i
  have hp (r) : π (Q.payer r) = P.payer r := by
    simp [π,relabel,P,Q,routedBook]
  have had (l i) : Q.ad l i = P.ad (π l) i := rfl
  have hak (l r) : Q.ak l r = P.ak (π l) r := rfl
  have hy (l i) : Q.yad l i = P.yad (π l) i := rfl
  have hz (l r) : Q.yak l r = P.yak (π l) r := rfl
  rcases i with (l|i)|r
  · change Q.rate (la l) = P.rate (la (π l))
    apply rate_a_of_rows (had l) (hak l)
    intro r i
    rw [← hp,π.injective.eq_iff]
    rfl
  · change Q.rate (ld i) = P.rate (ld i)
    rw [Q.rate_d,P.rate_d]
    simp only [CrossingBook.input,CrossingBook.birth,hD,had,hak]
    rw [Equiv.sum_comp π (fun l => -(P.D l i * P.ad l i)),
      Equiv.sum_comp π (fun l => ∑ k, (1 + P.D l k) * P.ad l k),
      Equiv.sum_comp π (fun l => ∑ r, P.ak l r)]
    rfl
  · change Q.rate (lk r) = P.rate (lk r)
    rw [Q.rate_k,P.rate_k]
    simp only [hy,hz]
    rw [Equiv.sum_comp π (fun l => ∑ i, P.yad l i),
      Equiv.sum_comp π (fun l => P.yak l r)]
    have hd : Q.dest = P.dest := rfl
    by_cases he : P.dest = r
    · rw [ite_eq_left (hd.trans he),ite_eq_left he]
      rfl
    · rw [ite_eq_right (fun h => he (hd.symm.trans h)),ite_eq_right he]
      rfl

end Glass.LeafTable
