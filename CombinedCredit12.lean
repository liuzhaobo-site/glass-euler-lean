import CreditRows12
import CreditSum12
import CloseCredit12
import ActualTarget12
import GridBudget12
import PayerCredit12

/-! The two estimates are applied to one common contact credit.
No smallness or boundedness of the weighted contact or payer totals is
assumed. -/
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

def payerCoeff (γ T : ℝ) := 8^8*(8^8*(2*T/(stateMatrix γ (reference γ) 0 0)))*4

def Closes (γ T V : ℝ) : Prop :=
  ∀ {M U D Q d : ℝ}, 0 ≤ M → 0 ≤ Q → d ≤ M → U ≤ 2*targetCoeff*M →
    D ≤ payerCoeff γ T*V*Q →
    Q ≤ rowCoeff γ T*(V*(U+D+d))*(8*V^2) + rowCoeff γ T*V^2*(4*V*U) + 288*T*V*Q →
    Q ≤ 2*(24*targetCoeff+8)*rowCoeff γ T*V^3*M ∧ U+D ≤ (2*targetCoeff+1)*M

theorem closes_small (hg : 1 < γ) (hT : 0 < T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {V : ℝ}, 0 < V → V ≤ ε → Closes γ T V := by
  have hh : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  have hγ := shockCoeff_pos hg
  obtain ⟨ε,hε,h⟩ := close_credit (by unfold rowCoeff; positivity : 0 < rowCoeff γ T)
    (by unfold payerCoeff; positivity : 0 < payerCoeff γ T) hT
    (by unfold targetCoeff; positivity : 0 < targetCoeff)
  exact ⟨ε,hε,fun hv he => h hv he⟩

set_option maxHeartbeats 550000 in
theorem combined_credit (hg : 1 < γ) (hc : IsCutProfile H₀)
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
    (htail : 2*((m:ℝ)^8)^2*m*δ*F.a.total H ≤ (σ*b^3)^2)
    (target : TargetBounds F.a J D F.d.X H₀ (meshWidth 0 N) hm z P (σ*b^3) δ U bad) :
    Charged m hm z P H₀ φ N F.a σ b (2*targetCoeff+1) := by
  have hT := cal.2.2.2.1
  let W := fun j => gridFactor hm z P (y j)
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
  refine ⟨B,bad,δ,hB,hd,target.card,?_,htail,?_⟩
  · unfold B
    rw [Finset.sum_add_distrib]
    refine (hclose hM (Finset.sum_nonneg fun j _ => hQ j) hδ target.sum hD' ?_).2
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
  intro v t ht j l hj hker
  obtain ⟨hjl,hlj,hj',hl'⟩ := kernel_group hc f.plan.kernel f.plan.small.1 site.speed ht hj hker
  exact ⟨hpay t ht j _ hj' l hlj,hpay t ht l _ hl' j hjl⟩

end Glass.Reverse12.Weighted.RateMap
