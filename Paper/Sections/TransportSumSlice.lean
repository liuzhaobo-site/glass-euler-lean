import Paper.Sections.Observables
import Paper.Sections.RunCompact
import Paper.Sections.FrozenLip

/-! §9.3. On each time slice retain the signed cancellation among
the a labels and among principal d labels before taking any norms. -/
noncomputable section
open Set MeasureTheory Filter Function
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H t : ℝ} {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {n : ℕ} {F : TrialRun ι κ ν α n H} {p : State}

theorem transport_sum_slice (hg : 1 < γ)
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (ht : t ∈ Icc 0 H) (S : Finset κ) (i : Fin 3) {ψ : Test} (hψ : UnitTest 1 H ψ) :
    |∫ x in Ioo (0:ℝ) 1, trialTransport γ F.U (bandsQ F.a F.d F.k) F.v F.R (t,x) i *
      ψ (t,x)| ≤
    ‖∑ l, ∫ x in Ioo (0:ℝ) 1, (F.a.labelDensity t x l * ψ (t,x)) •
      frozenTerm γ (trialZ γ F.U t x) (F.R t (la l)) (F.v t (la l))‖ +
    ‖∑ j ∈ S, ∫ x in Ioo (0:ℝ) 1, (F.d.labelDensity t x j * ψ (t,x)) •
      frozenTerm γ (trialZ γ F.U t x) (F.R t (ld j)) (F.v t (ld j))‖ +
    ‖∫ x in Ioo (0:ℝ) 1, ∑ j ∈ Sᶜ, (F.d.labelDensity t x j * ψ (t,x)) •
      frozenTerm γ (trialZ γ F.U t x) (F.R t (ld j)) (F.v t (ld j))‖ := by
  let Z := trialZ γ F.U t
  let q := bandsQ F.a F.d F.k t
  let L := fun (e : Labels ι κ ν) (x : ℝ) => (q e x * ψ (t,x)) •
    frozenTerm γ (Z x) (F.R t e) (F.v t e)
  let U := Ioo (0:ℝ) 1
  have hZ : Continuous Z := continuous_iff_continuousAt.mpr fun x => (hm.spatial t ht x).continuousAt
  have hc : Continuous (fun x => ψ (t,x)) :=
    hψ.1.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hi (e : Labels ι κ ν) : IntegrableOn (L e) U := by
    have hf : Continuous (fun x => frozenTerm γ (Z x) (F.R t e) (F.v t e)) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      have hh : Z x 0 0 ≠ 0 := (Real.exp_pos _).ne'
      have hs : Z x 2 2 ≠ 0 := (Real.exp_pos _).ne'
      exact (frozenTerm_smooth hg (x := (Z x,F.R t e,F.v t e)) hh hs).continuousAt.comp
        (f := fun z => (Z z,F.R t e,F.v t e)) (hZ.continuousAt.prodMk_nhds
          continuousAt_const)
    have hL : Continuous (L e) := ((bandsQ_spec F.a F.d F.k ht e).1.mul hc).smul hf
    exact (hL.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hzero (r : ν) (x : ℝ) : L (lk r) x = 0 := by
    unfold L
    rw [(hm.fixed t ht r).1,(hm.fixed t ht r).2]
    have hf : frozenTerm γ (Z x) (gasGenerator γ 0 (-1) 0) 0 = 0 :=
      stationary_flux_zero hg (Real.log (pressure γ (F.U t x))) (F.U t x 1)
        (entropy γ (F.U t x))
    rw [hf,smul_zero]
  let π : State →L[ℝ] ℝ := EuclideanSpace.proj i
  have he (x : ℝ) : trialTransport γ F.U (bandsQ F.a F.d F.k) F.v F.R (t,x) i * ψ (t,x) =
      π (∑ e, L e x) := by
    have hsum : (∑ e, L e x) = ψ (t,x) • trialTransport γ F.U (bandsQ F.a F.d F.k) F.v F.R (t,x) := by
      unfold trialTransport transportFlux
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [smul_smul, mul_comm (ψ (t,x))]
      rfl
    rw [hsum,map_smul,smul_eq_mul,mul_comm]
    rfl
  have hI : IntegrableOn (fun x => ∑ e, L e x) U := integrable_finsetSum _ fun e _ => hi e
  have hdecomp : (∫ x in U, ∑ e, L e x) =
      (∑ l, ∫ x in U, L (la l) x) + (∑ j ∈ S, ∫ x in U, L (ld j) x) +
      ∫ x in U, ∑ j ∈ Sᶜ, L (ld j) x := by
    rw [integral_finsetSum _ (fun e _ => hi e), Fintype.sum_sum_type,Fintype.sum_sum_type,
      integral_finsetSum _ (fun j _ => hi (ld j))]
    change ((∑ l, ∫ x in U, L (la l) x) + (∑ j, ∫ x in U, L (ld j) x)) +
      (∑ r, ∫ x in U, L (lk r) x) = _
    rw [add_assoc (∑ l, ∫ x in U, L (la l) x) (∑ j ∈ S, ∫ x in U, L (ld j) x),
      Finset.sum_add_sum_compl S]
    simp only [hzero,integral_zero,Finset.sum_const_zero,add_zero]
  simp_rw [he]
  rw [π.integral_comp_comm hI.integrable,← Real.norm_eq_abs]
  apply (PiLp.norm_apply_le (∫ x in U, ∑ e, L e x) i).trans
  rw [hdecomp]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

end Glass
