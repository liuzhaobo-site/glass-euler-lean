import Paper.Sections.CutBalance
import Paper.Sections.LocalPrimitive

/-! §9.3. Sum the fixed-mass generator derivative and the negative
unprojected cell correction over each positive-weight class. A class
missing the material interval contributes no spatial increment there. -/
noncomputable section
open MeasureTheory Set
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H t M : ℝ} {L N : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {U : Path} {l : Fin L}

def cutLeafSource (γ : ℝ) (a : TrialBand (Fin L) .a H) (U : Path)
    (H₀ : ℝ → ℝ) (N : ℕ) (t : ℝ) (k : Fin L) (x : ℝ) : GasMatrix :=
  let Z := stateMatrix γ (U t x)
  a.labelDensity t x k • (Z * cutSlope γ a H₀ (meshWidth 0 N) t k * Z⁻¹) -
    ∑ u : Fin (10*N), cellCorrection γ a U H₀ N u k t x

def cutGroupSource (γ : ℝ) (a : TrialBand (Fin L) .a H) (U : Path)
    (H₀ : ℝ → ℝ) (N : ℕ) (t : ℝ) (l : Fin L) (x : ℝ) : GasMatrix :=
  ∑ k : waveGroup a H₀ (meshWidth 0 N) t l, cutLeafSource γ a U H₀ N t k x

def cutPrimitive (γ : ℝ) (a : TrialBand (Fin L) .a H) (U : Path)
    (H₀ : ℝ → ℝ) (N : ℕ) (t : ℝ) (l : Fin L) (x : ℝ) : GasMatrix :=
  if envelopeHits a H₀ (meshWidth 0 N) t l then
    ∫ y in Iic x, cutGroupSource γ a U H₀ N t l y
  else 0

theorem cell_correction_integrable (ht : t ∈ Icc 0 H) (u : Fin (10*N)) (k : Fin L) :
    Integrable (cellCorrection γ a U H₀ N u k t) :=
  ((a.label_spec ht k).2.2.smul_const _).indicator (show MeasurableSet (meshCell 0 N u.val)
    from measurableSet_Icc)

theorem cut_leaf_integrable
    (ht : t ∈ Icc 0 H)
    (hZ : Continuous (fun x => stateMatrix γ (U t x)))
    (hu : ∀ x, IsUnit (stateMatrix γ (U t x))) (hM : 0 ≤ M)
    (hz : ∀ x, ‖stateMatrix γ (U t x)‖ ≤ M)
    (hz' : ∀ x, ‖(stateMatrix γ (U t x))⁻¹‖ ≤ M) (k : Fin L) :
    Integrable (cutLeafSource γ a U H₀ N t k) :=
  (cut_average_integrable (q := fun i x => a.labelDensity t x i)
    (fun i => (a.label_spec ht i).2.1) (fun i => (a.label_spec ht i).2.2)
    hZ hu hM hz hz' k (cutSlope γ a H₀ (meshWidth 0 N) t k)).sub
    (integrable_finsetSum _ fun u _ => cell_correction_integrable ht u k)

theorem cut_group_integrable
    (ht : t ∈ Icc 0 H)
    (hZ : Continuous (fun x => stateMatrix γ (U t x)))
    (hu : ∀ x, IsUnit (stateMatrix γ (U t x))) (hM : 0 ≤ M)
    (hz : ∀ x, ‖stateMatrix γ (U t x)‖ ≤ M)
    (hz' : ∀ x, ‖(stateMatrix γ (U t x))⁻¹‖ ≤ M) (l : Fin L) :
    Integrable (cutGroupSource γ a U H₀ N t l) :=
  integrable_finsetSum _ fun k _ => cut_leaf_integrable ht hZ hu hM hz hz' k.val

theorem cut_group_integral_zero
    (hN : 0 < N) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (ht : t ∈ Icc 0 H) (hs : SharedSpeed a H₀ (meshWidth 0 N))
    (hφ : IsLeafKernel φ) (hf : ∀ i, a.φ i = leafShape φ (meshWidth 0 N ^ 5))
    (hZ : Continuous (fun x => stateMatrix γ (U t x)))
    (hu : ∀ x, IsUnit (stateMatrix γ (U t x))) (hM : 0 ≤ M)
    (hz : ∀ x, ‖stateMatrix γ (U t x)‖ ≤ M)
    (hz' : ∀ x, ‖(stateMatrix γ (U t x))⁻¹‖ ≤ M)
    (he : envelopeHits a H₀ (meshWidth 0 N) t l) :
    (∫ x, cutGroupSource γ a U H₀ N t l x) = 0 := by
  let Z := fun x => stateMatrix γ (U t x)
  let I := waveGroup a H₀ (meshWidth 0 N) t l
  have hleaf (k : I) : (∫ x, cutLeafSource γ a U H₀ N t k x) =
      (∫ x, a.labelDensity t x k • (Z x * cutSlope γ a H₀ (meshWidth 0 N) t k * (Z x)⁻¹)) -
        ∑ u : Fin (10*N), ∫ x, cellCorrection γ a U H₀ N u k t x := by
    have hi := cut_average_integrable (q := fun i x => a.labelDensity t x i)
      (fun i => (a.label_spec ht i).2.1) (fun i => (a.label_spec ht i).2.2)
      hZ hu hM hz hz' k.val (cutSlope γ a H₀ (meshWidth 0 N) t k)
    have hj (u : Fin (10*N)) (_ : u ∈ Finset.univ) :=
      cell_correction_integrable (a := a) (γ := γ) (H₀ := H₀) (U := U) ht u k.val
    unfold cutLeafSource
    rw [integral_sub hi (integrable_finsetSum _ hj),integral_finsetSum _ hj]
  unfold cutGroupSource
  rw [integral_finsetSum _ (fun k _ => cut_leaf_integrable ht hZ hu hM hz hz' k.val)]
  simp_rw [hleaf]
  rw [Finset.sum_sub_distrib,group_cut_balance (γ := γ) (U := U) hN hc hw ht hs he hφ hf]
  exact sub_self _

theorem cut_group_source_zero
    (hφ : IsLeafKernel φ) (hw : 0 < meshWidth 0 N)
    (hf : ∀ i, a.φ i = leafShape φ (meshWidth 0 N ^ 5)) (x : ℝ)
    (hx : ∀ k : waveGroup a H₀ (meshWidth 0 N) t l, meshWidth 0 N ^ 5 ≤ |x - a.X k t|) :
    cutGroupSource γ a U H₀ N t l x = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  have hd : a.labelDensity t x k = 0 := by
    rw [TrialBand.labelDensity,hf,leafShape_zero hφ (pow_pos hw _) (hx k),mul_zero]
  simp [cutLeafSource,cellCorrection,indicator,hd]

theorem cut_group_source_support
    (hc : IsCutProfile H₀) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (ht : t ∈ Icc 0 H) (hs : SharedSpeed a H₀ (meshWidth 0 N))
    (hφ : IsLeafKernel φ) (hf : ∀ i, a.φ i = leafShape φ (meshWidth 0 N ^ 5))
    (l : Fin L) :
    Function.support (cutGroupSource γ a U H₀ N t l) ⊆
      Icc (a.X l t - meshWidth 0 N / 4) (a.X l t + meshWidth 0 N / 4) := by
  intro x hx
  by_contra hn
  apply hx
  apply cut_group_source_zero hφ hw.1 hf
  intro k
  by_contra! h
  have hd := a.group_distance hc hw.1 ht hs.1 hs.2.1 k.property (hs.2.2 l k)
  have hpow : meshWidth 0 N ^ 5 ≤ meshWidth 0 N / 16 := by
    have h₁ := pow_le_pow_left₀ hw.1.le hw.2 4
    rw [pow_succ]
    nlinarith only [hw.1,mul_le_mul_of_nonneg_right h₁ hw.1.le]
  apply hn
  constructor <;> linarith only [abs_le.mp hd,abs_lt.mp h,hpow,hw.1]

theorem cut_primitive
    (hN : 0 < N) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (ht : t ∈ Icc 0 H) (hs : SharedSpeed a H₀ (meshWidth 0 N))
    (hφ : IsLeafKernel φ) (hf : ∀ i, a.φ i = leafShape φ (meshWidth 0 N ^ 5))
    (hZ : Continuous (fun x => stateMatrix γ (U t x)))
    (hu : ∀ x, IsUnit (stateMatrix γ (U t x))) (hM : 0 ≤ M)
    (hz : ∀ x, ‖stateMatrix γ (U t x)‖ ≤ M)
    (hz' : ∀ x, ‖(stateMatrix γ (U t x))⁻¹‖ ≤ M)
    (he : envelopeHits a H₀ (meshWidth 0 N) t l) :
    let f := cutGroupSource γ a U H₀ N t l
    Integrable (fun x => ∫ y in Iic x, f y) ∧
    (∫ x in Ioo (0:ℝ) 1, ‖∫ y in Iic x, f y‖) ≤ meshWidth 0 N * ∫ y, ‖f y‖ := by
  intro f
  have hsupp := cut_group_source_support (γ := γ) (U := U) hc hw ht hs hφ hf l
  obtain ⟨hi,hm⟩ := local_primitive (cut_group_integrable ht hZ hu hM hz hz' l)
    (cut_group_integral_zero hN hc hw ht hs hφ hf hZ hu hM hz hz' he)
    (ae_of_all _ fun x hx => by_contra fun h => hx (hsupp h))
  exact ⟨hi,hm.trans (mul_le_mul_of_nonneg_right (by linarith only [hw.1])
    (integral_nonneg fun _ => norm_nonneg _))⟩

theorem cut_primitive_outside
    (hw : 0 < meshWidth 0 N)
    (hφ : IsLeafKernel φ) (hf : ∀ i, a.φ i = leafShape φ (meshWidth 0 N ^ 5))
    (he : ¬ envelopeHits a H₀ (meshWidth 0 N) t l)
    (hi : Integrable (cutGroupSource γ a U H₀ N t l))
    {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    (∫ z in Iic x, cutGroupSource γ a U H₀ N t l z) =
      ∫ z in Iic y, cutGroupSource γ a U H₀ N t l z := by
  apply local_primitive_const hi _ hx hy
  apply ae_of_all
  intro z hz
  apply cut_group_source_zero hφ hw hf
  intro k
  by_contra! h
  exact he ⟨k,k,z,Ioo_subset_Icc_self hz,by linarith only [abs_lt.mp h],
    by linarith only [abs_lt.mp h]⟩

theorem cut_primitive_control
    (hN : 0 < N) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (ht : t ∈ Icc 0 H) (hs : SharedSpeed a H₀ (meshWidth 0 N))
    (hφ : IsLeafKernel φ) (hf : ∀ i, a.φ i = leafShape φ (meshWidth 0 N ^ 5))
    (hZ : Continuous (fun x => stateMatrix γ (U t x)))
    (hu : ∀ x, IsUnit (stateMatrix γ (U t x))) (hM : 0 ≤ M)
    (hz : ∀ x, ‖stateMatrix γ (U t x)‖ ≤ M)
    (hz' : ∀ x, ‖(stateMatrix γ (U t x))⁻¹‖ ≤ M) (l : Fin L) :
    let f := cutGroupSource γ a U H₀ N t l
    let P := cutPrimitive γ a U H₀ N t l
    Integrable P ∧ (∫ x in Ioo (0:ℝ) 1, ‖P x‖) ≤ meshWidth 0 N * (∫ y, ‖f y‖) ∧
    ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, P x - P y = ∫ z in y..x, f z := by
  intro f P
  have hi : Integrable f := cut_group_integrable ht hZ hu hM hz hz' l
  by_cases he : envelopeHits a H₀ (meshWidth 0 N) t l
  · have hp : P = fun x => ∫ y in Iic x, f y := by
      funext x
      exact ite_eq_left he
    rw [hp]
    obtain ⟨hi',hl⟩ := cut_primitive hN hc hw ht hs hφ hf hZ hu hM hz hz' he
    exact ⟨hi',hl,fun _ _ _ _ =>
      intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn⟩
  have hp : P = 0 := by
    funext x
    exact ite_eq_right he
  rw [hp]
  refine ⟨integrable_zero _ _ _,?_,?_⟩
  · simp only [Pi.zero_apply,norm_zero,integral_zero]
    exact mul_nonneg hw.1.le (integral_nonneg fun _ => norm_nonneg _)
  intro x hx y hy
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
    cut_primitive_outside hw.1 hφ hf he hi hx hy,sub_self,Pi.zero_apply,Pi.zero_apply,sub_self]

end Glass
