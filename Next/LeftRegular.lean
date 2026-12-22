import Next.PriorRegular

/-! §§8.1,8.4. The a-family component for each fixed partition.
All cut patterns share one state Lipschitz constant at fixed width. -/
noncomputable section
open Set Metric
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ w r δ C K D : ℝ} {φ H₀ : ℝ → ℝ}

theorem SpeedRange.left_lip (h : SpeedRange γ r δ C K D)
    (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ)
      (P : CutPattern L) (t : ℝ) (v v' : SliceState L κ ν),
      positiveTotal v.2.1 ≤ δ → positiveTotal v'.2.1 ≤ δ →
      v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r →
      v'.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r →
      ∀ l, |leftVelocity γ H₀ φ w Z Y S P t v l -
        leftVelocity γ H₀ φ w Z Y S P t v' l| ≤ A * dist v v' := by
  obtain ⟨A,hA,ha⟩ := h.speed_lip L κ ν hg hc hφ hw
  obtain ⟨W,hW,he⟩ := priorCost_lip L κ ν hg hc hφ hw
  refine ⟨A * (2 + (L:ℝ) + W),by positivity,?_⟩
  intro Z Y S P t v v' hv hv' hm hm' l
  have hx : dist (leftEdge w P v.1.1 l) (leftEdge w P v'.1.1 l) ≤ dist v v' := by
    have hh := (leftEdge_lip w P l).dist_le_mul v.1.1 v'.1.1
    rw [NNReal.coe_one,one_mul] at hh
    exact hh.trans ((show dist v.1.1 v'.1.1 ≤ dist v.1 v'.1 from le_max_left _ _).trans
      (le_max_left _ _))
  have hi : |blockMass P (fun i => v.2.1 (la i)) l -
      blockMass P (fun i => v'.2.1 (la i)) l| ≤ (L:ℝ) * dist v v' := by
    refine (blockMass_sub_le P _ _ l).trans ?_
    have hd (i : Fin L) : |v.2.1 (la i) - v'.2.1 (la i)| ≤ dist v v' := by
      rw [← Real.dist_eq]
      refine (dist_le_pi_dist _ _ (la i)).trans ?_
      exact (show dist v.2.1 v'.2.1 ≤ dist v.2 v'.2 from le_max_left _ _).trans
        (le_max_right _ _)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => hd i)
  have hb (z : SliceState L κ ν) (hz : positiveTotal z.2.1 ≤ δ) :
      |priorCost γ H₀ φ w Z Y S P t z l| ≤ δ :=
    (slice_correction_bound hg hc hφ hw Z Y S t z _).trans hz
  unfold leftVelocity
  refine (ha Z Y S t v v' hv hv' hm hm' 1 (Or.inr rfl) _ _ _ _ _ _
    ((blockMass_le_total P v l).trans hv) ((blockMass_le_total P v' l).trans hv')
    (hb v hv) (hb v' hv')).trans ?_
  rw [mul_assoc,add_mul,add_mul,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add le_rfl hx) hi)
    (he Z Y S P t v v' (hv.trans h.small) (hv'.trans h.small) l)) hA.le

theorem SliceRange.left_continuous {p : Glass.State} (h : SliceRange γ p r δ C)
    {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Y : ν → ℝ) (S : Finset κ) (P : CutPattern L) (v : SliceState L κ ν)
    (hv : positiveTotal v.2.1 ≤ δ) (hm : v.2.2 ∈ closedBall (stateMatrix γ p) r)
    (l : Fin L) :
    Continuous (fun q : (Fin L → ℝ) × ℝ => leftVelocity γ H₀ φ w q.1 Y S P q.2 v l) := by
  unfold leftVelocity
  exact h.sliceSpeed_continuous hg hc hφ hw Y S v hv hm 1
    continuous_const continuous_const (priorCost_continuous hg H₀ φ w Y S P v l)

end Glass.LeafTable
