import Next.CellLaws

/-! §§7.3,8.1,8.5. Fix the destination, payer, launch weights and
designation independently of the coefficients in the three rows. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H c b : ℝ} {N n : ℕ} {H₀ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {B : CellField c b σ}

structure RoutedCell (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (B : CellField c b σ) : Prop where
  point : ∀ j P p y t v x,
    let Q := B j P p y t v x
    (¬ Silent Q → x ∈ meshCell 0 N Q.dest.val) ∧
    (∀ a, Q.payer a = σ.symm (comp H N n (a,j))) ∧ Q.w = y Q.dest

theorem RoutedCell.route (h : RoutedCell H₀ hw B) (hH : 0 < H)
    (u : Branch c b σ → ℝ → EState H N n) (p : Branch c b σ)
    (j : LaunchBatch H N) (t : ℝ) (ht : t ∈ Ico (launchTime j) (launchEnd j)) (x : ℝ) :
    let Q := orbitBook hH H₀ hw B u p t x
    (¬ Silent Q → x ∈ meshCell 0 N Q.dest.val) ∧
    (∀ a, Q.payer a = σ.symm (comp H N n (a,j))) ∧
    Q.w = atLaunch H₀ hw j (u p (launchTime j)) Q.dest := by
  unfold orbitBook
  rw [batchOf_eq hH hw.1 ht]
  exact h.point j (pattern H₀ (meshWidth 0 N) (leftStart σ p) t) p
    (atLaunch H₀ hw j (u p (launchTime j))) t (u p t) x

theorem RoutedCell.route_ae (h : RoutedCell H₀ hw B) (hH : 0 < H)
    (u : Branch c b σ → ℝ → EState H N n) (p : Branch c b σ) :
    let P := orbitBook hH H₀ hw B u p
    ∀ j : LaunchBatch H N, ∀ᵐ t ∂volume.restrict (Ico (launchTime j) (launchEnd j)),
      ∀ᵐ x : ℝ, (¬ Silent (P t x) → x ∈ meshCell 0 N (P t x).dest.val) ∧
        (∀ a, (P t x).payer a = σ.symm (comp H N n (a,j))) ∧
        (P t x).w = atLaunch H₀ hw j (u p (launchTime j)) (P t x).dest := by
  intro P j
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  exact Eventually.of_forall (h.route hH u p j t ht)

/-- Each pair is the signed (f,y) of the corresponding row of (7.6). -/
structure CellPairs (H : ℝ) (N n : ℕ) where
  ad : Fin (count H N n) → TrialLabels H N n → ℝ × ℝ
  ak : Fin (count H N n) → Fin (10*N) → ℝ × ℝ
  kd : Fin (10*N) → TrialLabels H N n → ℝ × ℝ

def CellPairs.zero : CellPairs H N n :=
  ⟨fun _ _ => (0,0),fun _ _ => (0,0),fun _ _ => (0,0)⟩

abbrev CellPairField (c b : ℝ) (σ : Order H N n) :=
  LaunchBatch H N → CutPattern (count H N n) → Branch c b σ →
    LaunchWeights N (TrialLabels H N n) → ℝ → EState H N n → Fin (10*N) → ℝ → CellPairs H N n

def routedBook (σ : Order H N n) (j : LaunchBatch H N) (y : LaunchWeights N (TrialLabels H N n))
    (d : Fin (10*N)) (q : CellPairs H N n) :
    CrossingBook (Fin (count H N n)) (TrialLabels H N n) (Fin (10*N)) where
  w := y d
  dest := d
  payer := fun a => σ.symm (comp H N n (a,j))
  D := assignedFlag (sortedTag σ) (DyadicLabel.indices (TrialLabels.embed H N n))
  ad := fun l i => (q.ad l i).1
  ak := fun l r => (q.ak l r).1
  kd := fun r i => (q.kd r i).1
  yad := fun l i => (q.ad l i).2
  yak := fun l r => (q.ak l r).2
  ykd := fun r i => (q.kd r i).2

theorem routedBook_silent (σ : Order H N n) (j : LaunchBatch H N)
    (y : LaunchWeights N (TrialLabels H N n)) (d : Fin (10*N)) :
    Silent (routedBook σ j y d CellPairs.zero) :=
  ⟨fun _ _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩⟩

def routedField (dest : ℝ → Fin (10*N)) (f : CellPairField c b σ) : CellField c b σ :=
  fun j P p y t v x => routedBook σ j y (dest x)
    (if x ∈ meshCell 0 N (dest x).val then f j P p y t v (dest x) x else CellPairs.zero)

theorem routedField_routed (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (dest : ℝ → Fin (10*N)) (f : CellPairField c b σ) :
    RoutedCell H₀ hw (routedField dest f) := by
  constructor
  intro j P p y t v x Q
  refine ⟨?_,fun _ => rfl,rfl⟩
  intro hq
  change x ∈ meshCell 0 N (dest x).val
  by_contra hx
  apply hq
  dsimp only [Q,routedField]
  rw [ite_eq_right hx]
  exact routedBook_silent σ j y (dest x)

end Glass.LeafTable
