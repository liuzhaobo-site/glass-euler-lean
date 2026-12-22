import Next.Snapshot
import Paper.Sections.MixIncrement

/-! §§7.2, 8.4. Spatial L¹ estimates at two arbitrary states. The
coefficient is uniform in the prescribed stationary centres. -/
open MeasureTheory Set
open scoped NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {φ : ℝ → ℝ} {w B : ℝ}

theorem centreAt_dist (Y : ν → ℝ) (v v' : SliceState L κ ν)
    (i : Labels (Fin L) κ ν) : |centreAt Y v i - centreAt Y v' i| ≤ dist v v' := by
  rw [← Real.dist_eq]
  have h : dist v.1 v'.1 ≤ dist v v' := by
    rw [show dist v v' = max (dist v.1 v'.1) (dist v.2 v'.2) from Prod.dist_eq]
    exact le_max_left _ _
  rw [Prod.dist_eq,max_le_iff] at h
  rcases i with (j|j)|j
  · exact (dist_le_pi_dist _ _ j).trans h.1
  · exact (dist_le_pi_dist _ _ j).trans h.2
  · exact (dist_self (Y j)).trans_le dist_nonneg

theorem sliceQ_lip (hφ : IsLeafKernel φ) (hw : 0 < w) (hB : 0 ≤ B)
    (i : Labels (Fin L) κ ν) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : ν → ℝ) (v v' : SliceState L κ ν),
      positiveTotal v.2.1 ≤ B → positiveTotal v'.2.1 ≤ B →
      (∫ x, |sliceQ φ w Y v i x - sliceQ φ w Y v' i x|) ≤ K * dist v v' := by
  have hr := widthAt_pos hw i
  have hc := leafShape_compact hφ hr
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc
    (leafShape_smooth hφ _) (by simp)
  let D : ℝ := 2*volume.real (tsupport (leafShape φ (widthAt w i)))*C
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨1+B*D,by positivity,?_⟩
  intro Y v v' _ hv'
  let m := max (v.2.1 i) 0
  let m' := max (v'.2.1 i) 0
  let f := fun x => leafShape φ (widthAt w i) (x-centreAt Y v i)
  let g := fun x => leafShape φ (widthAt w i) (x-centreAt Y v' i)
  obtain ⟨_,hf,_,hi,he⟩ := leafShape_translate hφ hr (centreAt Y v i)
  have hj : Integrable g := (leafShape_translate hφ hr (centreAt Y v' i)).2.2.2.1
  have hdiff : Integrable (fun x => |f x - g x|) := (hi.sub hj).abs
  have hs : (∫ x, |f x - g x|) ≤ D * dist v v' :=
    (shape_translation_bound hc hC _ _).trans (mul_le_mul_of_nonneg_left
      (centreAt_dist Y v v' i) hD)
  have hm : m' ≤ B := (Finset.single_le_sum
    (f := fun j => max (v'.2.1 j) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ i)).trans hv'
  have hδ : |m - m'| ≤ dist v v' := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [← Real.dist_eq]
    refine (dist_le_pi_dist _ _ i).trans ?_
    rw [Prod.dist_eq,show dist v.2 v'.2 = max (dist v.2.1 v'.2.1) (dist v.2.2 v'.2.2)
      from Prod.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  calc
    _ ≤ ∫ x, |m - m'| * f x + m' * |f x - g x| := by
      apply integral_mono (((hi.const_mul m).sub (hj.const_mul m')).abs)
        ((hi.const_mul _).fun_add (hdiff.const_mul _))
      intro x
      change |m * f x - m' * g x| ≤ _
      rw [show m * f x - m' * g x = (m-m') * f x + m' * (f x - g x) by ring]
      apply (abs_add_le _ _).trans_eq
      rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ f x from hf x),
        abs_of_nonneg (show 0 ≤ m' from le_max_right _ _)]
    _ = |m - m'| + m' * (∫ x, |f x - g x|) := by
      rw [integral_add (hi.const_mul _) (hdiff.const_mul _),integral_const_mul,
        integral_const_mul,show (∫ x, f x) = 1 from he,mul_one]
    _ ≤ dist v v' + B * (D * dist v v') := add_le_add hδ
      (mul_le_mul hm hs (integral_nonneg fun _ => abs_nonneg _) hB)
    _ = _ := by ring

theorem sliceQ_lip_all (hφ : IsLeafKernel φ) (hw : 0 < w) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : ν → ℝ) (v v' : SliceState L κ ν),
      positiveTotal v.2.1 ≤ B → positiveTotal v'.2.1 ≤ B →
      ∀ i, (∫ x, |sliceQ φ w Y v i x - sliceQ φ w Y v' i x|) ≤ K * dist v v' := by
  choose K hk hh using fun i : Labels (Fin L) κ ν => sliceQ_lip hφ hw hB i
  refine ⟨∑ i, K i,Finset.sum_nonneg (fun i _ => hk i),?_⟩
  intro Y v v' hv hv' i
  exact (hh i Y v v' hv hv').trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hk i) (Finset.mem_univ i)) dist_nonneg)

end Glass.LeafTable
