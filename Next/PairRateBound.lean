import Next.RateRegular

/-! §8.4. Bounds on allocation arrays give bounds on the signed rates. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H c b : ℝ} {N n : ℕ} {σ : Order H N n}
    {H₀ : ℝ → ℝ} {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

def PairsClose (q q' : CellPairs H N n) (ε : ℝ) : Prop :=
  (∀ l i, ‖q.ad l i - q'.ad l i‖ ≤ ε) ∧
  (∀ l r, ‖q.ak l r - q'.ak l r‖ ≤ ε) ∧
  (∀ r i, ‖q.kd r i - q'.kd r i‖ ≤ ε)

theorem atLaunch_abs (hc : IsCutProfile H₀)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (j : LaunchBatch H N) (u : EState H N n) (d : Fin (10*N)) (i : TrialLabels H N n) :
    |atLaunch H₀ hw j u d i| ≤ 1 := by
  have h : FullSplit (atLaunch H₀ hw j u d) :=
    (TrialLabels.table H N n).fullSplit hc hw hf j d _
  rw [abs_of_nonneg (h.1 i)]
  exact (Finset.single_le_sum (f := atLaunch H₀ hw j u d) (fun i _ => h.1 i)
    (Finset.mem_univ i)).trans_eq h.2

theorem pairBook_change (H : ℝ) (N n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c b : ℝ} {σ : Order H N n} (hN : 0 < N) (f g : CellPairField c b σ)
      (j P p) (y : LaunchWeights N (TrialLabels H N n)) (t v v' z),
      (∀ d i, |y d i| ≤ 1) → ∀ ε : ℝ, 0 ≤ ε →
      (∀ d, PairsClose (f j P p y t v d z) (g j P p y t v' d z) ε) →
      ∀ i, |(pairBook hN f j P p y t v z).rate i -
        (pairBook hN g j P p y t v' z).rate i| ≤ K*ε := by
  obtain ⟨K,hK,h⟩ := routed_rate_lip H N n (B := 1) zero_le_one
  refine ⟨K,hK,?_⟩
  intro c b σ hN f g j P p y t v v' z hy ε hε hd i
  unfold pairBook routedField trimPairs
  split
  · split
    · have a := hd (destination hN z)
      have r := h σ j y _ (hy (destination hN z)) _ _ ε hε a.1 a.2.1 a.2.2
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using
        (pi_norm_le_iff_of_nonneg (mul_nonneg hK hε)).mp r i
    · simp only [sub_self,abs_zero]
      exact mul_nonneg hK hε
  · simp only [sub_self,abs_zero]
    exact mul_nonneg hK hε

theorem pairBook_bound (H : ℝ) (N n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c b : ℝ} {σ : Order H N n} (hN : 0 < N) (f : CellPairField c b σ)
      (j P p) (y : LaunchWeights N (TrialLabels H N n)) (t v z),
      (∀ d i, |y d i| ≤ 1) → ∀ ε : ℝ, 0 ≤ ε →
      (∀ d, PairsClose (f j P p y t v d z) CellPairs.zero ε) →
      ∀ i, |(pairBook hN f j P p y t v z).rate i| ≤ K*ε := by
  obtain ⟨K,hK,h⟩ := pairBook_change H N n
  refine ⟨K,hK,?_⟩
  intro c b σ hN f j P p y t v z hy ε hε hd i
  let g : CellPairField c b σ := fun _ _ _ _ _ _ _ _ => CellPairs.zero
  have he : pairBook hN g j P p y t v z = routedBook σ j y (destination hN z) CellPairs.zero := by
    simp only [g,pairBook,routedField,trimPairs,ite_self]
  have hh := h hN f g j P p y t v v z hy ε hε hd i
  rwa [he,(routedBook_silent σ j y _).rates.2.2.2 i,sub_zero] at hh

end Glass.LeafTable
