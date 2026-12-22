import Paper.Sections.CellCorrection

/-! §9.3. Adjacent closed cells share endpoints of measure zero. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ H t w : ℝ} {L N : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {U : Path} {l : Fin L}


theorem integral_mesh_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hN : 0 < N) (hf : Integrable f) :
    (∑ u : Fin (10*N), ∫ x in meshCell 0 N u.val, f x) =
      ∫ x in Icc (-(1:ℝ)/8) (9/8), f x := by
  have hg := mesh_geometry 0 hN
  have hz : meshEdge 0 N (10*N) = 9/8 := by simpa using hg.2.2.1
  have hle (i) : meshEdge 0 N i ≤ meshEdge 0 N (i+1) :=
    sub_nonneg.mp ((mesh_width_pos 0 hN).le.trans_eq (hg.2.2.2 i).symm)
  have hi (k) (_ : k < 10*N) : IntervalIntegrable f volume
      (meshEdge 0 N k) (meshEdge 0 N (k+1)) := hf.intervalIntegrable
  rw [Fin.sum_univ_eq_sum_range (fun k => ∫ x in meshCell 0 N k, f x)]
  have he := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [hg.2.1,hz,intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc] at he
  exact (Finset.sum_congr rfl fun i _ => by
    rw [intervalIntegral.integral_of_le (hle i),← integral_Icc_eq_integral_Ioc]; rfl).trans he

theorem cell_correction_integral (hN : 0 < N) (ht : t ∈ Icc 0 H)
    (hs : ∀ x ∉ Icc (-(1:ℝ)/8) (9/8), a.labelDensity t x l = 0) :
    (∑ u : Fin (10*N), ∫ x, cellCorrection γ a U H₀ N u l t x) =
      a.m l t • groupCorrection γ a U H₀ (meshWidth 0 N) t l := by
  let D := groupCorrection γ a U H₀ (meshWidth 0 N) t l
  have hi : Integrable (fun x => a.labelDensity t x l • D) :=
    (a.label_spec ht l).2.2.smul_const D
  have hz (x) (hx : x ∉ Icc (-(1:ℝ)/8) (9/8)) : a.labelDensity t x l • D = 0 := by
    rw [hs x hx,zero_smul]
  unfold cellCorrection
  simp_rw [meshCell,integral_indicator measurableSet_Icc]
  change (∑ u : Fin (10*N), ∫ x in meshCell 0 N u.val, a.labelDensity t x l • D) = _
  rw [integral_mesh_sum hN hi,setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_smul_const,a.label_mass]

end Glass
