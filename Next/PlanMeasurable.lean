import Next.PairLaws

/-! §8.4. It suffices to extend the pairs read along the actual cut
pattern on the closed slab. The frozen launch weights may vary by batch. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H c b : ℝ} {N n : ℕ} {σ : Order H N n} {H₀ : ℝ → ℝ}

theorem orbit_on_slab {f : CellPairField c b σ}
    (hH : 0 < H) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hN : 0 < N)
    (u : Branch c b σ → ℝ → EState H N n) (p : Branch c b σ)
    (hf : ∀ j y d,
      let g := fun t x => f j (pattern H₀ (meshWidth 0 N) (leftStart σ p) t) p y t (u p t) d x
      ∃ G : ℝ → ℝ → CellPairs H N n, (∀ t ∈ Icc 0 H, ∀ x, g t x = G t x) ∧
        (∀ l i, Measurable (fun z : ℝ × ℝ => (G z.1 z.2).ad l i)) ∧
        (∀ l r, Measurable (fun z : ℝ × ℝ => (G z.1 z.2).ak l r)) ∧
        (∀ r i, Measurable (fun z : ℝ × ℝ => (G z.1 z.2).kd r i))) :
    MeasurableRows (orbitBook hH H₀ hw (pairBook hN f) u p) := by
  dsimp only at hf
  choose G he hm using hf
  let f' : CellPairField c b σ := fun j _ _ y t _ d x => G j y d t x
  have hg : PairMeasurable f' := fun j _ _ y _ _ d => hm j y d
  have heq : orbitBook hH H₀ hw (pairBook hN f) u p =
      orbitBook hH H₀ hw (pairBook hN f') u p := by
    funext t x
    simp only [orbitBook,pairBook,routedField,trimPairs,f']
    by_cases ht : t ∈ Icc 0 H
    · simp only [ite_eq_left ht,he _ _ _ t ht x]
    · simp only [ite_eq_right ht]
  rw [heq]
  let Y := fun j => atLaunch H₀ hw j (u p (launchTime j))
  let Q := pattern H₀ (meshWidth 0 N) (leftStart σ p)
  refine MeasurableRows.select (batchOf hH hw.1) (measurableSet_batchOf hH hw.1)
    (fun j t => pairBook hN f' j (Q t) p (Y j) t (u p t)) ?_
  intro j
  refine MeasurableRows.select Q (measurableSet_pattern hc _ _)
    (fun P t => pairBook hN f' j P p (Y j) t (u p t)) ?_
  intro P
  exact hg.trim.rows (destination_measurable hN) j P p (Y j)
    (fun _ => u p 0) continuous_const

end Glass.LeafTable
