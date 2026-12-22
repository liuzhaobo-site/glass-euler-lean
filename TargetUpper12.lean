import LabelLower12

/-! Upper comparison of any actual first-family mass on an arbitrary
subinterval. The same estimate holds for compensating labels, since
the subtracted debit is nonnegative. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {a : ι → ℝ} {d : κ → ℝ} {k : ν → ℝ} {Q : JointBook ι κ ν}
  {M : Labels ι κ ν → GasMatrix} {Tad : ι → κ → GasMatrix}
  {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix} {h T : ℝ}
  (hr : Q.JointRules h T a d k M Tad Tak Tkd)
  (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i) (hk : ∀ r, 0 ≤ k r)

include hr ha hd hk in
theorem left_allowance (hh : 0 < h) (hT : 0 ≤ T) (l : ι) :
    Q.jointRate (la l) ≤ 2*T/h*a l*((∑ i, d i)+(∑ r, k r)) := by
  rw [Q.left,mul_add]
  refine (sub_le_self _ (hr.amount_nonneg hd hk l)).trans ?_
  rw [JointBook.gain,Finset.mul_sum,Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_)
    (Finset.sum_le_sum fun r _ => (le_abs_self _).trans ?_)
  · exact ((hr.ad l i).share (Or.inl rfl) (ha l) (hd i) rfl (Or.inl rfl)).bound
      hh hT (ha l) (hd i)
  · exact ((hr.ak l r).share (Or.inl rfl) (ha l) (hk r) rfl (Or.inl rfl)).bound
      hh hT (ha l) (hk r)

variable {H γ V K : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H}
    {S : Finset κ} {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y : ν → ℝ}
    {τ : κ → ℝ} {J : Finset (Fin L)}
    (f : FiniteRun γ V T F H₀ φ r S y) (s : SiteRun γ V T F H₀ φ r S y J τ)

include f s in
theorem target_upper (hH : 0 ≤ H) (hT : 0 < T) (hv : 0 < V)
    (hs : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1)
    (hK : 8*(2*T/(stateMatrix γ (reference γ) 0 0))*V ≤ K) (l : Fin L)
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ H) :
    F.a.m l t ≤ exp K * F.a.m l u := by
  let C := 2*T/(stateMatrix γ (reference γ) 0 0)
  have hh : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  have hc : 0 ≤ C := by unfold C; positivity
  obtain ⟨spend,q,_⟩ := f.bounds hH hv hT hs
  obtain ⟨ha,hdm⟩ := rate_ac F.a l hH (f.ba hH hT) (fun v h => (f.balances hH hT v h).1 l)
  have hi := allowance_integrable F.a F.d F.k l C
  obtain ⟨hj,hg⟩ := leaf_time_rate F.d F.k (i := .a) (m := F.a.m l)
    (u := allowance F.a F.d F.k l C) (fun h => by cases h) (fun h => by cases h)
    hH hc (F.a.lip l) (F.a.speed l) (F.a.shape l) (F.a.compact l)
    (F.a.nonneg l) (F.a.prob l) q.td q.tk (F.a.cont l)
    hi.integral_prod_left.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
      refine Eventually.of_forall fun x => ?_
      have hz := mul_nonneg (mul_nonneg hc (F.a.density_pos h x l))
        (add_nonneg (F.d.density_nonneg t h x) (F.k.density_nonneg t h x))
      rw [allowance,abs_of_nonneg hz,max_eq_left (F.a.pos l t h)]
      exact le_rfl)
  have hsub : Icc u t ⊆ Icc 0 H := Icc_subset_Icc hu ht
  have ha' := ha.mono (show uIcc u t ⊆ uIcc 0 H by
    rwa [uIcc_of_le hut,uIcc_of_le hH])
  have h₀ := F.a.pos l u ⟨hu,hut.trans ht⟩
  refine le_trans ((mass_factors_of_rate hu hut ht hj).2 _ ha' h₀ |>.1 ?_)
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hK) h₀)
  refine ae_restrict_of_ae_restrict_of_subset hsub ?_
  filter_upwards [hdm,hg,hi.prod_right_ae,spend.rate_slices,s.weights,
    ae_restrict_mem measurableSet_Icc] with v hdm' hg' hi' hh' hs' hv'
  rw [max_eq_left (F.a.pos l v hv')] at hg'
  rw [hdm',← hg']
  refine integral_mono_ae (hh' (la l)) hi' ?_
  filter_upwards [hs'] with x hx
  obtain ⟨Q,_,_,_,he,hr,_⟩ := hx
  rw [he]
  exact left_allowance hr (F.a.density_pos hv' x) (F.d.density_pos hv' x)
    (F.k.density_pos hv' x) hh hT.le l

end Glass.Reverse12.Weighted
