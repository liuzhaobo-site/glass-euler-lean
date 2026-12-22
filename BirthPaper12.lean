import CellSource12
import CombinedCredit12

/-! Keep the weighted contact estimate of (9.5) explicitly. cellBirth
is the nonnegative source in the actual stationary mass ODE, including
the allowance used to dominate the acoustic births. Its variation
estimate is stronger than a bound on terminal mass alone. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted.RateMap
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T K b σ C t x w a δ η : ℝ} {L N n m : ℕ} {F : MeshRun (Fin L) κ ν N n H}
    {H₀ φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {hm : 0 < m}
    {S : Finset κ} {J : Finset (Fin L)} {M : Schedule H N S J}
    {r : Fin (10*N) ≃ ν} {D : Fin L → κ → ℝ} {y : ν → ℝ}
    {U : Fin L → ℝ} {bad : Fin L → Finset (Fin L)}


theorem source_credit (hh : 0 ≤ H) (hT : 0 < T) (hv : 0 < V)
    (hs : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1)
    (f : FiniteRun γ V T F H₀ φ r S y) (W : ν → ℝ → ℝ)
    (hW : ∀ j t, 0 ≤ W j t)
    (ht : ∀ j, ContinuousOn (W j) (Icc 0 H) ∧ AntitoneOn (W j) (Icc 0 H)) (j : ν) :
    IntegrableOn (fun t => W j t * cellBirth F T j t) (Icc 0 H) ∧
    (∫ t in Icc 0 H, W j t * cellBirth F T j t) ≤
      (1+8*(36*T)*V) * credit H (W j) (spaceRate F.P (lk j)) := by
  let Q := credit H (W j) (spaceRate F.P (lk j))
  obtain ⟨hQ,hI,hc⟩ := credit_bound F.k f.bk (fun l => (f.plan.stationary l).1) ht hW j
  obtain ⟨R,hR⟩ := receiving_balance f hh hT hv hs le_rfl j
  have hi := IntegrableOn.continuousOn_mul (ht j).1
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hh).mp hR.births) isCompact_Icc
  have hr := ((intervalIntegrable_iff_integrableOn_Icc_of_le hh).mp hR.rate).abs
  have hd := (rate_ac F.k j hh f.bk (fun t h => (f.balances hh hT t h).2.2 j)).2
  refine ⟨hi,le_trans (integral_mono_ae hi.integrable (hI.integrable.add (hr.mul_const Q))
    ?_) ?_⟩
  · filter_upwards [hd,hR.ode,ae_restrict_mem measurableSet_Icc] with t he ho h
    change _ ≤ W j t * |spaceRate F.P (lk j) t| + |R t| * Q
    have hle : cellBirth F T j t ≤ |spaceRate F.P (lk j) t| + |R t| * F.k.m j t := by
      rw [ho] at he
      change R t * F.k.m j t + cellBirth F T j t = spaceRate F.P (lk j) t at he
      linarith only [he,le_abs_self (spaceRate F.P (lk j) t),
        mul_le_mul_of_nonneg_right (neg_le_abs (R t)) (F.k.pos j t h)]
    exact (mul_le_mul_of_nonneg_left hle (hW j t)).trans (by
      rw [mul_add,mul_left_comm (W j t) |R t|]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc t h) (abs_nonneg (R t))))
  rw [integral_add' hI.integrable (hr.mul_const Q),integral_mul_const,add_mul,one_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hQ)
  simpa only [intervalIntegral.integral_of_le hh,← integral_Icc_eq_integral_Ioc] using hR.bound

set_option maxHeartbeats 550000 in
theorem weighted_birth (hg : 1 < γ) (hc : IsCutProfile H₀)
    (cal : Calibrated γ (stateMatrix γ (reference γ) 0 0) η a T)
    (hh : 0 ≤ H) (hv : V ∈ Ioc (0:ℝ) (1/4))
    (hs : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1)
    (hclose : Closes γ T V)
    (hf : √(meshWidth 0 N) ≤ 1/(m:ℝ))
    (g : Fixed γ V F H₀ φ r S y J M D)
    (f : FiniteRun γ V T F H₀ φ r S y)
    (site : SiteRun γ V T F H₀ φ r S y J M.d.time)
    (slices : ∀ t ∈ Ico 0 H, Slice γ V (stateMatrix γ (reference γ) 0 0) η F t)
    (he : ∀ j, y (r j) = meshCenter N j) (hp : Listed F m P)
    (hM : 0 ≤ σ*b^3) (hd : 0 ≤ δ) (hδ : (m:ℝ)^8*m*δ ≤ σ*b^3)
    (target : TargetBounds F.a J D F.d.X H₀ (meshWidth 0 N) hm z P (σ*b^3) δ U bad) :
    let W := fun j => gridFactor hm z P (y j)
    let C := 2*(24*targetCoeff+8)*rowCoeff γ T
    (∑ j, credit H (W j) (spaceRate F.P (lk j))) ≤ C*V^3*(σ*b^3) ∧
    (∀ j, IntegrableOn (fun t => W j t * cellBirth F T j t) (Icc 0 H)) ∧
    (∑ j, ∫ t in Icc 0 H, W j t * cellBirth F T j t) ≤ (1+8*(36*T)*V)*(C*V^3*(σ*b^3)) := by
  intro W C
  have hT := cal.2.2.2.1
  let Q := fun j => credit H (W j) (spaceRate F.P (lk j))
  have hW (j t) : 0 ≤ W j t := (theta_weight (Y := P t) hm z (y j)).1
  have ht (j) : ContinuousOn (W j) (Icc 0 H) ∧ AntitoneOn (W j) (Icc 0 H) := by
    refine factor_time hm z ?_ (y j)
    intro k hk hk'
    obtain ⟨i,hi⟩ := hp k hk hk'
    refine ⟨(F.d.lip i).continuousOn.congr hi,?_⟩
    intro s hs t ht hst
    change P t k ≤ P s k
    rw [hi s hs,hi t ht]
    linarith only [hst,(acoustic_secants (F.d.lip i) (f.plan.right i).1 hs ht hst).2]
  have hcredits := credit_bound F.k f.bk (fun j => (f.plan.stationary j).1) ht hW
  have hQ (j) : 0 ≤ Q j := (hcredits j).1
  have hcontact (j t) (ht : t ∈ Icc 0 H) : W j t * F.k.m j t ≤ Q j := (hcredits j).2.2 t ht
  obtain ⟨D',hD,hD',hdebit⟩ := payer_credit (hm := hm) (z := z) site hcontact hf hT hh hv.1 hs hp hQ
  let B := fun l => U l + D' l
  have hB (l) : 0 ≤ B l := add_nonneg (target.nonneg l) (hD l)
  have hpay (t) (ht : t ∈ Icc 0 H) (l u) (hu : |F.a.X l t-u| ≤ 2*meshWidth 0 N)
      (j) (hj : grouped F.a H₀ (meshWidth 0 N) t j l) :
      missed B bad δ F.a (gridFactor hm z P u t) t l j := by
    by_cases hl : l ∈ J
    · exact Or.inl ((hdebit l hl t ht u hu).trans (le_add_of_nonneg_left (target.nonneg l)))
    exact (target.grouped_cap t ht l hl u hu j hj).imp_left
      (fun h => h.trans (le_add_of_nonneg_right (hD l)))
  have htotal : (∑ j, Q j) ≤ C*V^3*(σ*b^3) := by
    refine (hclose hM (Finset.sum_nonneg fun j _ => hQ j) hδ target.sum hD' ?_).1
    have hC : 0 < rowCoeff γ T := by
      have := shockCoeff_pos hg
      have h₀ : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
      unfold rowCoeff
      positivity
    have hb₀ : 0 ≤ (∑ l, B l) + (m:ℝ)^8*m*δ :=
      add_nonneg (Finset.sum_nonneg fun l _ => hB l) (by positivity)
    rw [← Finset.sum_add_distrib]
    refine sum_credit_rates (w := W) f hh hT hv.1 hs (mul_nonneg hC.le (mul_nonneg hv.1.le hb₀))
      (mul_nonneg hC.le (sq_nonneg V)) target.nonneg hQ hW (fun j => (hcredits j).2.1)
      (fun j => rfl) ?_
    rw [← restrict_Ico_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact Eventually.of_forall fun x => credit_rows (hm := hm) (z := z) (P := P) hg hc cal
      ⟨hv.1.le,hv.2⟩ g (slices t ht) ht he site.speed hB target.nonneg hQ
      (fun j => hcontact j t (Ico_subset_Icc_self ht)) hd target.card (hpay t (Ico_subset_Icc_self ht))
      (target.overlap t (Ico_subset_Icc_self ht)) x
  have hbound := source_credit hh hT hv.1 hs f W hW ht
  refine ⟨htotal,fun j => (hbound j).1,?_⟩
  have hV := hv.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ 1+8*(36*T)*V))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (hbound j).2

end Glass.Reverse12.Weighted.RateMap
