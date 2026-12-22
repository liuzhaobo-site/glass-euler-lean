import CellLower12

/-! Pointwise signs of the joint rows, then lower comparisons for
the two acoustic labels and the receiving contact. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {a : ι → ℝ} {d : κ → ℝ} {k : ν → ℝ} {Q : JointBook ι κ ν}
  {M : Labels ι κ ν → GasMatrix} {Tad : ι → κ → GasMatrix}
  {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix} {h T : ℝ}
  (hr : Q.JointRules h T a d k M Tad Tak Tkd)
  (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i) (hk : ∀ r, 0 ≤ k r)

include hr ha hd hk in
theorem protected_left {l : ι} (h₀ : Q.amount l = 0) : 0 ≤ Q.jointRate (la l) := by
  rw [Q.left,h₀,sub_zero]
  exact add_nonneg (Finset.sum_nonneg fun i _ => by
    simpa using (hr.ad l i).signed (Or.inl rfl) (ha l) (hd i))
    (Finset.sum_nonneg fun r _ => by simpa using (hr.ak l r).signed (Or.inl rfl) (ha l) (hk r))

private theorem sum_loss {f g : ι → ℝ} {c : ℝ} (h : ∀ j, |f j| ≤ c * g j) :
    0 ≤ (∑ j, f j) + c*(∑ j, g j) := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ => neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans (h i))

include hr ha hd hk in
theorem protected_right (hh : 0 < h) (hT : 0 ≤ T) (i : κ) :
    0 ≤ Q.jointRate (ld i) + (2*T/h)*d i*((∑ l, a l)+(∑ r, k r)) := by
  have h₁ : ∀ l, |-(Q.D l i * Q.ad l i)| ≤ 2*T/h*d i*a l := by
    intro l
    apply AcousticShare.bound _ hh hT (hd i) (ha l)
    rcases hr.flag l i with e|e
    · exact Or.inl (by simp [e])
    rw [e,one_mul]
    exact (hr.ad l i).share (Or.inl rfl) (ha l) (hd i) (mul_comm _ _) (Or.inr rfl)
  have h₂ : ∀ r, |Q.kd r i| ≤ 2*T/h*d i*k r := fun r =>
    ((hr.kd r i).share (Or.inr rfl) (hk r) (hd i) (mul_comm _ _) (Or.inl rfl)).bound
      hh hT (hd i) (hk r)
  have h₃ : 0 ≤ Q.birth i := by
    apply mul_nonneg (hr.weights.full.2.1 i)
    refine add_nonneg (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => ?_)
      (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun r _ => ?_)
    · refine mul_nonneg ?_ (by simpa using (hr.ad l j).signed (Or.inl rfl) (ha l) (hd j))
      rcases hr.flag l j with e|e <;> rw [e] <;> norm_num
    simpa using (hr.ak l r).signed (Or.inl rfl) (ha l) (hk r)
  rw [Q.right,JointBook.input,mul_add]
  linarith only [sum_loss h₁,sum_loss h₂,h₃]

include hr ha hd hk in
theorem protected_contact (hh : 0 < h) (hT : 0 ≤ T) (r : ν) :
    (if Q.dest = r then ∑ l, ∑ i, Q.yad l i else 0) ≤
      Q.jointRate (lk r) + (36*T)*k r*((∑ l, a l)+(∑ i, d i)) := by
  have h₁ : ∀ l, |Q.yak l r| ≤ 36*T*k r*a l := by
    intro l
    rw [mul_assoc (36*T),mul_comm (k r)]
    exact (hr.ak l r).stationary_bound hh hT (Or.inl rfl) (ha l) (hk r)
  have h₂ : ∀ i, |Q.ykd r i| ≤ 36*T*k r*d i := by
    intro i
    rw [mul_assoc (36*T)]
    exact (hr.kd r i).stationary_bound hh hT (Or.inr rfl) (hk r) (hd i)
  rw [Q.stationary,mul_add]
  linarith only [sum_loss h₁,sum_loss h₂]

variable {H γ V K : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H}
    {S : Finset κ} {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y : ν → ℝ}
    {τ : κ → ℝ} {J : Finset (Fin L)}
    (f : FiniteRun γ V T F H₀ φ r S y) (s : SiteRun γ V T F H₀ φ r S y J τ)

include f s in
theorem target_lower (hH : 0 ≤ H) (hT : 0 < T) (hK : 0 ≤ K) (l : Fin L) (hl : l ∉ J) :
    LowerBalance K H (F.a.m l) := by
  obtain ⟨hac,hd⟩ := rate_ac F.a l hH (f.ba hH hT) (fun t ht => (f.balances hH hT t ht).1 l)
  refine ⟨F.a.pos l 0 (left_mem_Icc.mpr hH),hac,fun _ => 0,intervalIntegrable_const,?_,by simpa using hK⟩
  filter_upwards [hd,s.weights,ae_restrict_mem measurableSet_Icc] with t h hrows ht
  rw [h,zero_mul]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hrows] with x hx
  obtain ⟨Q,_,_,_,he,hr,hsite,_⟩ := hx
  change 0 ≤ (F.P t x).rate (la l)
  rw [he]
  exact protected_left hr (F.a.density_pos ht x) (F.d.density_pos ht x) (F.k.density_pos ht x)
    (hsite.payer _ hl)

include f s in
theorem principal_lower (hH : 0 ≤ H) (hT : 0 < T) (hv : 0 < V)
    (hs : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1)
    (hK : 8*(2*T/(stateMatrix γ (reference γ) 0 0))*V ≤ K) (i : κ) :
    LowerBalance K H (F.d.m i) := by
  have hh : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  obtain ⟨spend,q,_⟩ := f.bounds hH hv hT hs
  refine (rate_allowance F.d F.a F.k i (fun h => by cases h) (fun h => by cases h)
    hH (by positivity : 0 ≤ 2*T/(stateMatrix γ (reference γ) 0 0)) hK q.ta q.tk f.bd
    (fun t ht => (f.balances hH hT t ht).2.1 i)
    (fun t x => (F.P t x).rate (ld i)) (spend.rate_slices.mono fun _ h => h (ld i))
    (fun _ => rfl) ?_).1
  filter_upwards [s.weights,ae_restrict_mem measurableSet_Icc] with t hrows ht
  filter_upwards [hrows] with x hx
  obtain ⟨Q,_,_,_,he,hr,_⟩ := hx
  rw [he]
  exact protected_right hr (F.a.density_pos ht x) (F.d.density_pos ht x) (F.k.density_pos ht x)
    hh hT.le i

end Glass.Reverse12.Weighted
