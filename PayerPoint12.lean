import PayerWeight12
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ} {p : State}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap


variable {a b δ : ℝ}





variable {m : ℕ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {hm : 0 < m}


/-- A fixed row at the spatial node. Only rows with an actual payment
need the weighted inequality for the contact mass. -/
theorem weighted_debit
    {R : JointBook (Fin L) κ ν} {A : Labels (Fin L) κ ν → GasMatrix}
    {Tad : Fin L → κ → GasMatrix} {Tak : Fin L → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    {α : Fin L → ℝ} {d : κ → ℝ} {k k' : ν → ℝ} {U : Fin L → ℝ}
    (hr : R.JointRules h T α d k A Tad Tak Tkd) (hh : 0 < h) (hT : 0 ≤ T)
    (ha : ∀ l, 0 ≤ α l) (hd : ∀ i, 0 ≤ d i) (hk : ∀ j, 0 ≤ k j)
    (hk' : ∀ j, 0 ≤ k' j) (hu : ∀ l, 0 ≤ U l)
    (hedge : ∀ l, R.amount l ≠ 0 → ∀ j, U l * k j ≤ 8^8 * k' j) :
    (∑ l, U l * max (-(R.jointRate (la l))) 0) ≤
      (8^8 * (2*T/h)) * ((∑ j, k' j) * ∑ i, d i) := by
  let C := (8^8 * (2*T/h)) * ((∑ j, k' j) * ∑ i, d i)
  have hc : 0 ≤ C := by
    have hk₀ := Finset.sum_nonneg (s := Finset.univ) (f := k') fun i _ => hk' i
    have hd₀ := Finset.sum_nonneg (s := Finset.univ) (f := d) fun i _ => hd i
    unfold C
    positivity
  have hw := hr.weights.full.1
  refine (Finset.sum_le_sum (g := fun l => R.u l * C) ?_).trans_eq ?_
  · intro l _
    have hg : 0 ≤ R.gain l := by
      apply add_nonneg
      · exact Finset.sum_nonneg fun i _ => by
          simpa using (hr.ad l i).signed (Or.inl rfl) (ha l) (hd i)
      exact Finset.sum_nonneg fun j _ => by
        simpa using (hr.ak l j).signed (Or.inl rfl) (ha l) (hk j)
    rw [JointBook.left]
    have h₁ : max (-(R.gain l-R.amount l)) 0 ≤ R.amount l :=
      max_le (by linarith only [hg]) (hr.amount_nonneg hd hk l)
    refine (mul_le_mul_of_nonneg_left h₁ (hu l)).trans ?_
    by_cases hz : R.amount l = 0
    · rw [hz,mul_zero]
      exact mul_nonneg (hw.1 l) hc
    rw [JointBook.amount,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hw.1 l)
    unfold C
    rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_assoc,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h₃ : -R.kd j i ≤ (2*T/h)*k j*d i :=
      (neg_le_abs _).trans (((hr.kd j i).share (Or.inr rfl) (hk j) (hd i) rfl (Or.inl rfl)).bound
        hh hT (hk j) (hd i))
    refine (mul_le_mul_of_nonneg_left h₃ (hu l)).trans ?_
    calc
      _ = (2*T/h)*(U l*k j)*d i := by ring
      _ ≤ (2*T/h)*(8^8*k' j)*d i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hedge l hz j) (by positivity)) (hd i)
      _ = _ := by ring
  rw [← Finset.sum_mul,hw.2,one_mul]

def stationaryCredit (k : TrialBand ν .k H) (Q : ν → ℝ) (hQ : ∀ i, 0 ≤ Q i) : TrialBand ν .k H :=
  { k with m := fun i _ => Q i, cont := fun _ => continuousOn_const, pos := fun i _ _ => hQ i }

theorem credit_cross (k : TrialBand ν .k H) (d : TrialBand κ .d H) (hH : 0 ≤ H)
    (Q : ν → ℝ) (hQ : ∀ i, 0 ≤ Q i) (hd : d.total H ≤ 2*V) :
    (stationaryCredit k Q hQ).cross d H ≤ 4*V * ∑ i, Q i := by
  have hm := d.running (right_mem_Icc.mpr hH)
  refine (interaction_bound (m := fun i _ => Q i) (P := fun i => runningMass (d.m i) H)
    hH (by norm_num : (0:ℝ) < 1/2) (fun i => (k.lip i).continuousOn)
    (fun i => (d.lip i).continuousOn) (fun _ => continuousOn_const) d.cont hQ
    (fun i => (hm i).1) (fun _ _ _ => le_rfl)
    (fun i t ht => ⟨d.pos i t ht,(hm i).2 _ ht⟩) k.shape k.compact k.nonneg k.prob
    d.shape d.nonneg d.prob
    (fun j i => gap_of_bands (show SpeedBand.k ≠ .d by intro he; cases he) (k.lip j) (d.lip i)
      (k.speed j) (d.speed i))).trans ?_
  rw [mul_comm (4*V)]
  exact mul_le_mul_of_nonneg_left (by unfold TrialBand.total at hd; linarith only [hd])
    (Finset.sum_nonneg fun i _ => hQ i)


theorem paid_distance {R : JointBook (Fin L) κ ν} {l : Fin L} {j : ν}
    (hs : s ∈ Icc (0:ℝ) H) (shape : Shapes F.a F.d F.k y φ w)
    (step : Step F.a F.d R y w s x) (hl : R.amount l ≠ 0)
    (hj : F.k.labelDensity s x j ≠ 0) :
    |F.a.X l s - y j| ≤ 5 * √w := by
  obtain ⟨a,ha,ht,hsite,_⟩ := step.start (Or.inl ⟨l,hl⟩)
  have h₁ := abs_le.mp (hsite l hl)
  have h₂ : |x-y j| ≤ 2*w := by
    by_contra! hn
    apply hj
    rw [TrialBand.labelDensity,(shape.stationary j).2.1,(shape.stationary j).2.2 _ hs,
      leafShape_zero shape.kernel (by linarith [shape.small.1] : 0 < 2*w) hn.le,mul_zero]
  have h₃ := acoustic_secants (F.a.lip l) (shape.left l).1 ha hs ht.1
  have h₄ : w ≤ √w := by
    have hw := Real.sqrt_le_one.mpr (shape.small.2.trans (by norm_num : (1:ℝ)/16 ≤ 1))
    simpa [Real.mul_self_sqrt shape.small.1.le] using mul_le_mul_of_nonneg_right hw (sqrt_nonneg w)
  exact abs_le.mpr ⟨by linarith [h₁.1,h₁.2,ht.1,ht.2,h₃.1,h₃.2,(abs_le.mp h₂).1,shape.small.1],
    by linarith [h₁.1,h₁.2,ht.1,ht.2,h₃.1,h₃.2,(abs_le.mp h₂).2,shape.small.1]⟩

theorem paid_contact (hm : 0 < m) (hf : √w ≤ 1/(m:ℝ)) (hs : s ∈ Icc (0:ℝ) H)
    (shape : Shapes F.a F.d F.k y φ w) {R : JointBook (Fin L) κ ν}
    (step : Step F.a F.d R y w s x) {Q : ν → ℝ} (hq : ∀ j, 0 ≤ Q j)
    (hcredit : ∀ j, payerWeight hm z P (y j) s * F.k.m j s ≤ Q j)
    (l : Fin L) (hl : R.amount l ≠ 0) (j : ν) :
    payerWeight hm z P (F.a.X l s) s * F.k.labelDensity s x j ≤
      8^8 * (stationaryCredit F.k Q hq).labelDensity s x j := by
  by_cases hj : F.k.labelDensity s x j = 0
  · rw [hj,mul_zero]
    exact mul_nonneg (by norm_num) ((stationaryCredit F.k Q hq).density_pos hs x j)
  have h := payer_close hm z P s hf (paid_distance hs shape step hl hj)
  refine (mul_le_mul_of_nonneg_right h (F.k.density_pos hs x j)).trans ?_
  rw [TrialBand.labelDensity,TrialBand.labelDensity]
  change 8^8 * payerWeight hm z P (y j) s *
    (F.k.m j s * F.k.φ j (x - F.k.X j s)) ≤ 8^8 * (Q j * F.k.φ j (x - F.k.X j s))
  rw [mul_assoc,← mul_assoc (payerWeight hm z P (y j) s)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcredit j) (F.k.nonneg j _))
    (by norm_num)



end RateMap
end Glass.Reverse12.Weighted

