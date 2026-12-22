import Next.SliceCorrection
import Next.SliceDensityLip
import Next.SliceFieldRegular

/-! §8.1. The density in the correction of the wave speed on a frozen
slice. The set of preceding envelopes is handled separately. -/
noncomputable section
open MeasureTheory Set
open scoped Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {γ w : ℝ} {H₀ φ : ℝ → ℝ}

def correctionDensity (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (S : Finset κ) (t : ℝ) (v : SliceState L κ ν) (x : ℝ) :=
  ∑ i ∈ transverseLabels γ (sliceField γ H₀ w Z S t v),
    sliceQ φ w Y v i x * soundRate γ (sliceField γ H₀ w Z S t v i)

theorem correctionDensity_integrable (hφ : IsLeafKernel φ) (hw : 0 < w)
    (γ : ℝ) (H₀ : ℝ → ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (S : Finset κ) (t : ℝ) (v : SliceState L κ ν) :
    Integrable (correctionDensity γ H₀ φ w Z Y S t v) :=
  integrable_finsetSum _ fun i _ => (sliceQ_spec hφ hw Y v i).2.2.1.mul_const _

theorem correctionDensity_eq (hg : 1 < γ) (H₀ H₀' : ℝ → ℝ) (w : ℝ)
    (Z Z' : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t t' : ℝ) (v : SliceState L κ ν) (x : ℝ) :
    correctionDensity γ H₀ φ w Z Y S t v x = correctionDensity γ H₀' φ w Z' Y S t' v x := by
  unfold correctionDensity
  refine Finset.sum_congr (slice_transverse_eq hg hg H₀ H₀' w w Z Z' S S t t' v v) ?_
  intro i hi
  rcases (slice_transverse_iff hg H₀' w Z' S t' v i).mp hi with ⟨j,rfl⟩|⟨j,rfl⟩ <;> rfl

theorem correctionDensity_bound (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ)
      (v : SliceState L κ ν), positiveTotal v.2.1 ≤ 1 → ∀ x,
        |correctionDensity γ H₀ φ w Z Y S t v x| ≤ K := by
  obtain ⟨A,hA⟩ := (leafShape_compact hφ (pow_pos hw 5)).exists_bound_of_continuous
    (leafShape_smooth hφ _).continuous
  obtain ⟨B,hB⟩ := (leafShape_compact hφ (mul_pos two_pos hw)).exists_bound_of_continuous
    (leafShape_smooth hφ _).continuous
  let K := max 0 (max A B)
  have hK : 0 ≤ K := le_max_left _ _
  have hψ (i : Labels (Fin L) κ ν) (x : ℝ) : leafShape φ (widthAt w i) x ≤ K := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    rcases i with i|i
    · exact (hA x).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hB x).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K,hK,?_⟩
  intro Z Y S t v hv x
  let I := transverseLabels γ (sliceField γ H₀ w Z S t v)
  have hi : (∑ i ∈ I, max (v.2.1 i) 0) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun _ _ _ => le_max_right _ _)).trans hv
  unfold correctionDensity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ I, max (v.2.1 i) 0 * K := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hn := (sliceQ_spec hφ hw Y v i).2.1 x
      rw [abs_mul,abs_of_nonneg hn]
      exact (mul_le_of_le_one_right hn (slice_sound_bound hg hc w Z S t v i)).trans
        (mul_le_mul_of_nonneg_left (hψ i _) (le_max_right _ _))
    _ ≤ K := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hK hi

private def rateMap (γ : ℝ) : GasMatrix →L[ℝ] ℝ where
  toFun := soundRate γ
  map_add' _ _ := by simp only [soundRate,columnQ,Matrix.add_apply]; ring
  map_smul' _ _ := by simp only [soundRate,columnQ,Matrix.smul_apply,RingHom.id_apply,smul_eq_mul]; ring
  cont := soundRate_continuous γ

theorem correctionDensity_lip (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ)
      (v v' : SliceState L κ ν), positiveTotal v.2.1 ≤ 1 → positiveTotal v'.2.1 ≤ 1 →
      (∫ x, |correctionDensity γ H₀ φ w Z Y S t v x - correctionDensity γ H₀ φ w Z Y S t v' x|)
        ≤ K * dist v v' := by
  obtain ⟨D,hD,hd⟩ := sliceQ_lip_all (L := L) (κ := κ) (ν := ν) hφ hw zero_le_one
  obtain ⟨A,hA,ha⟩ := sliceField_lip L κ ν hg hc
  let B := ‖rateMap γ‖ * A
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨Fintype.card (Labels (Fin L) κ ν) * (D+B),by positivity,?_⟩
  intro Z Y S t v v' hv hv'
  let I := transverseLabels γ (sliceField γ H₀ w Z S t v)
  let q := sliceQ φ w Y v
  let p := sliceQ φ w Y v'
  let r := fun i => soundRate γ (sliceField γ H₀ w Z S t v i)
  let s := fun i => soundRate γ (sliceField γ H₀ w Z S t v' i)
  let f := fun i x => |q i x - p i x| + p i x * |r i - s i|
  have hq := sliceQ_spec hφ hw Y v
  have hp := sliceQ_spec hφ hw Y v'
  have hi (i) : Integrable (fun x => |q i x - p i x|) :=
    ((hq i).2.2.1.sub (hp i).2.2.1).abs
  have hf (i) : Integrable (f i) := (hi i).add ((hp i).2.2.1.mul_const _)
  have hb (i) : |r i - s i| ≤ B * dist v v' := by
    have h := (rateMap γ).le_opNorm (sliceField γ H₀ w Z S t v i - sliceField γ H₀ w Z S t v' i)
    rw [map_sub,Real.norm_eq_abs] at h
    unfold B
    rw [mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (ha w Z S t v v' i hv hv') (norm_nonneg _))
  have hi' := correctionDensity_integrable hφ hw γ H₀ Z Y S t
  calc
    _ ≤ ∫ x, ∑ i ∈ I, f i x := by
      apply integral_mono ((hi' v).sub (hi' v')).abs (integrable_finsetSum _ fun i _ => hf i)
      intro x
      change |correctionDensity γ H₀ φ w Z Y S t v x - correctionDensity γ H₀ φ w Z Y S t v' x| ≤ _
      unfold correctionDensity
      rw [slice_transverse_eq hg hg H₀ H₀ w w Z Z S S t t v' v,← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      change |q i x * r i - p i x * s i| ≤ |q i x - p i x| + p i x * |r i - s i|
      rw [show q i x * r i - p i x * s i =
        (q i x - p i x) * r i + p i x * (r i - s i) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ p i x from (hp i).2.1 x)]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _)
        (slice_sound_bound hg hc w Z S t v i)) le_rfl
    _ = ∑ i ∈ I, ∫ x, f i x := integral_finsetSum _ fun i _ => hf i
    _ ≤ ∑ _i ∈ I, (D+B) * dist v v' := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm : (∫ x, p i x) ≤ 1 := (hp i).2.2.2.trans_le
        ((Finset.single_le_sum (f := fun j => max (v'.2.1 j) 0)
          (fun _ _ => le_max_right _ _) (Finset.mem_univ i)).trans hv')
      unfold f
      rw [integral_add (hi i) ((hp i).2.2.1.mul_const _),integral_mul_const,add_mul]
      exact add_le_add (hd Y v v' hv hv' i)
        ((mul_le_of_le_one_left (abs_nonneg _) hm).trans (hb i))
    _ ≤ ∑ _i : Labels (Fin L) κ ν, (D+B) * dist v v' :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun _ _ _ => by positivity)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

end Glass.LeafTable
