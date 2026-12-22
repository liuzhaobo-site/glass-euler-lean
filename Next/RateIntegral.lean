import Next.RateRegular

/-! §8.4. All signed rates are supported in one finite union of closed
mesh cells. No integrable majorant off this compact set is needed. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal
namespace Glass.LeafTable
variable {N n : ℕ} {H c b : ℝ} {σ : Order H N n}

def cellUnion (N : ℕ) : Set ℝ := ⋃ d : Fin (10*N), meshCell 0 N d.val

theorem cellUnion_compact (N : ℕ) : IsCompact (cellUnion N) :=
  isCompact_iUnion fun _ => isCompact_Icc

theorem off_cellUnion (hN : 0 < N) (f : CellPairField c b σ) (j P p y t v)
    {z : ℝ} (hz : z ∉ cellUnion N) (i : FieldLabel H N n) :
    (pairBook hN f j P p y t v z).rate i = 0 := by
  have h : z ∉ meshCell 0 N (destination hN z).val := fun h =>
    hz (mem_iUnion.mpr ⟨destination hN z,h⟩)
  have hs : Silent (pairBook hN f j P p y t v z) := by
    unfold pairBook routedField
    rw [ite_eq_right h]
    exact routedBook_silent σ j y _
  exact hs.rates.2.2.2 i

variable {X ι : Type*} [Fintype ι] {s : Set X} {F : X → ℝ → ι → ℝ}

private theorem bound_cellUnion {B : ℝ} (f : ℝ → ℝ)
    (hb : ∀ z, |f z| ≤ B) (hz : ∀ z ∉ cellUnion N, f z = 0) (z : ℝ) :
    ‖f z‖ ≤ (cellUnion N).indicator (fun _ => B) z := by
  by_cases h : z ∈ cellUnion N
  · rw [indicator_of_mem h,Real.norm_eq_abs]
    exact hb z
  · simp [indicator_of_notMem h,hz z h]

omit [Fintype ι] in
theorem rate_integral_continuous [TopologicalSpace X] [FirstCountableTopology X] {B : ℝ}
    (hm : ∀ x ∈ s, ∀ i, AEStronglyMeasurable (fun z => F x z i) volume)
    (hb : ∀ x ∈ s, ∀ z i, |F x z i| ≤ B)
    (hz : ∀ x ∈ s, ∀ z ∉ cellUnion N, ∀ i, F x z i = 0)
    (hc : ∀ z i, ContinuousOn (fun x => F x z i) s) :
    ContinuousOn (fun x i => ∫ z, F x z i) s := by
  apply continuousOn_pi.mpr
  intro i
  have hk := cellUnion_compact N
  have hi : IntegrableOn (fun _ => B) (cellUnion N) :=
    integrableOn_const hk.measure_lt_top.ne
  exact continuousOn_of_dominated (F := fun x z => F x z i)
    (fun x h => hm x h i)
    (fun x h => ae_of_all _ (bound_cellUnion _ (fun z => hb x h z i)
      (fun z h' => hz x h z h' i)))
    (hi.integrable_indicator hk.measurableSet) (ae_of_all _ fun z => hc z i)

theorem rate_integral_lip [PseudoMetricSpace X] {K : ℝ} (hk : 0 ≤ K)
    (hi : ∀ x ∈ s, ∀ i, Integrable (fun z => F x z i))
    (hz : ∀ x ∈ s, ∀ z ∉ cellUnion N, ∀ i, F x z i = 0)
    (hl : ∀ x ∈ s, ∀ y ∈ s, ∀ z i, |F x z i - F y z i| ≤ K * dist x y) :
    LipschitzOnWith ⟨K * volume.real (cellUnion N),by positivity⟩
      (fun x i => ∫ z, F x z i) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hk (measureReal_nonneg)) dist_nonneg)).mpr
  intro i
  simp only [Pi.sub_apply]
  rw [← integral_sub (hi x hx i) (hi y hy i),mul_right_comm K]
  have he (z) (h : z ∉ cellUnion N) : F x z i - F y z i = 0 := by
    rw [hz x hx z h i,hz y hy z h i,sub_self]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  apply norm_setIntegral_le_of_norm_le_const (cellUnion_compact N).measure_lt_top
  exact fun z _ => by rw [Real.norm_eq_abs]; exact hl x hx y hy z i

end Glass.LeafTable
