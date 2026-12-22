import Next.SnapshotGeometry
import Next.PaymentField
import Next.PrefixBands

/-! Realize the row bounds before integrating in space. The auxiliary mass
parameter in Geometry is the current clipped sum, with no past maxima. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ r δ C w : ℝ} {φ H₀ : ℝ → ℝ} {L N : ℕ}
    {κ ν : Type} [Fintype κ] [Fintype ν]

variable {H c b K D : ℝ} {n : ℕ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

theorem SpeedRange.snapshot_gaps (h : SpeedRange γ r δ C K D)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ) (a : ℝ)
    (P : CutPattern L) (t : ℝ) (v : SliceState L κ ν) (hv : positiveTotal v.2.1 ≤ δ)
    (hm : v.2.2 ∈ Metric.closedBall (stateMatrix γ (reference γ)) r) :
    let V := sliceVelocity γ H₀ φ w Z Y S τ a P t v
    (∀ l i, V (la l) - V (ld i) ∈ Icc (1/2:ℝ) 3) ∧
    (∀ l k, V (la l) - V (lk k) ∈ Icc (1/2:ℝ) 3) ∧
    ∀ k i, V (lk k) - V (ld i) ∈ Icc (1/2:ℝ) 3 := by
  intro V
  have hl (l) : |V (la l) - 1| < 1/2 := h.left hg hc hφ hw Z Y S P t v hv hm l
  have hd (i) : |V (ld i) + 1| < 1/2 := h.right hg hc hφ hw Z Y S τ a t v hv hm i
  have hk (k) : V (lk k) = 0 := rfl
  refine ⟨?_,?_,?_⟩
  · intro l i
    constructor <;> linarith only [abs_lt.mp (hl l),abs_lt.mp (hd i)]
  · intro l k
    rw [hk]
    constructor <;> linarith only [abs_lt.mp (hl l)]
  · intro k i
    rw [hk]
    constructor <;> linarith only [abs_lt.mp (hd i)]

theorem RowRange.snapshot_rules (hr : RowRange γ r δ C K D) (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) :
    ∃ θ J : ℝ, 0 < θ ∧ θ ≤ δ ∧ 0 < J ∧
      ∀ {H c b : ℝ} {N n : ℕ} {σ : Order H N n}
        (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hN : 0 < N),
        meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)) →
        ∀ (j : LaunchBatch H N) P (p : Branch c b σ) (u : EState H N n) (t : ℝ),
        t ∈ Icc 0 H → ∀ v : EState H N n, positiveTotal v.2.1 ≤ θ →
        v.2.2 ∈ Metric.closedBall (stateMatrix γ (reference γ)) r → ∀ x,
        AtStateRules (stateMatrix γ (reference γ) 0 0) J φ v x
          (actualBook γ H₀ φ c b σ hN j P p (atLaunch H₀ hw j u) t v x) := by
  have hh : 0 < stateMatrix γ (reference γ) 0 0 := Real.exp_pos _
  obtain ⟨θ,_,J,hθ,_,hJ,solve⟩ := book_realize hg hh
  refine ⟨min θ δ,J,lt_min hθ hr.mass,min_le_right _ _,hJ,?_⟩
  intro H c b N n σ hw hN hf j P p u t ht v hv hm x
  obtain ⟨htot,hδ⟩ := le_min_iff.mp hv
  let w := meshWidth 0 N
  let Y₀ := meshCenter N
  let Z := leftStart σ p
  let S := principalSet H N n
  let d := destination hN x
  let y := atLaunch H₀ hw j u
  let U := sliceProfile γ H₀ φ w Z Y₀ S t v
  let A := snapshotMatrix γ H₀ φ w Z Y₀ S t v
  let M := sliceColumns γ H₀ φ w Z Y₀ S t v A
  obtain ⟨V,ε,he,hG,hε⟩ := hr.snapshot_geometry (hw := hw) hg hc hφ hf σ j u d Z t v hδ hm x
  by_cases hx : x ∈ meshCell 0 N d.val
  · let Q := routedBook σ j y d (actualPairs γ H₀ φ c b σ j P p y t v d x)
    have hp : (routedBook σ j y d CellPairs.zero).SamePlan Q := ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨had,hak,hkd⟩ := hr.snapshot_gaps hg hc hφ hw.1 Z Y₀ S
      (TrialLabels.table H N n).time (launchTime j) P t v hδ hm
    obtain ⟨T₁,T₂,T₃,hsol⟩ := chosenPairs_equations hh he (hG.mono (hδ.trans hε))
      (slice_payment_field hg hc φ Z P t v U x) had hak hkd hp
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    have hQ : actualBook γ H₀ φ c b σ hN j P p y t v x = Q := by
      unfold actualBook pairBook routedField
      rw [ite_eq_left hx,trimPairs,ite_eq_left ht]
    rw [hQ]
    exact ⟨M,T₁,T₂,T₃,(solve Q (hp.geometry (hG.mono htot)) hsol).1⟩
  · have hQ : actualBook γ H₀ φ c b σ hN j P p y t v x =
        routedBook σ j y d CellPairs.zero := by
      unfold actualBook pairBook routedField
      rw [ite_eq_right hx]
    rw [hQ]
    refine ⟨M,0,0,0,hG.weight,hG.flag,?_,?_,?_⟩
    all_goals intro _ _; exact Or.inl ⟨rfl,rfl,rfl⟩

end Glass.LeafTable
