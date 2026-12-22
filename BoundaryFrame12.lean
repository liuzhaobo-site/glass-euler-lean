import Paper.Sections.Charts

/-! The uniform compact physical range of the conserved solution also
bounds the primitive trajectory, and its time Lipschitz estimate
transfers back to conserved variables. -/
noncomputable section
open Set MeasureTheory Filter Metric
namespace Glass.Boundary12
variable {γ L T : ℝ} {w : Path}

theorem physical_frame (hg : 1 < γ)
    (hu : Admissible γ L T (fun t x => conserved γ (w t x)))
    (hw : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, PhysicalW (w t x))
    (ht : TimeLip L T w) :
    (∃ K : Set State, IsCompact K ∧ K ⊆ {u | PhysicalW u} ∧
      ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, w t x ∈ K) ∧
    TimeLip L T (fun t x => conserved γ (w t x)) := by
  obtain ⟨K,hK,hp,hv⟩ := hu.2.1
  let R := primitive γ '' K
  have hr : IsCompact R := hK.image_of_continuousOn ((primitive_smooth γ).continuousOn.mono hp)
  have hs : R ⊆ {u | PhysicalW u} := by
    rintro _ ⟨u,hu,rfl⟩
    exact hp hu
  have hv' (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ x ∂dx L, w t x ∈ R := by
    filter_upwards [hv t ht,hw t ht] with x hx hx'
    exact ⟨conserved γ (w t x),hx,primitive_conserved hg hx'.1⟩
  refine ⟨⟨R,hr,hs,hv'⟩,?_⟩
  obtain ⟨B,hB⟩ := hr.isBounded.exists_norm_le
  have hsub : R ⊆ closedBall 0 B := fun u hu => by
    rw [mem_closedBall,dist_zero_right]
    exact hB u hu
  obtain ⟨C,hC⟩ := ((conserved_smooth γ).contDiffOn).exists_lipschitzOnWith
    (by decide) (convex_closedBall (0:State) B) (isCompact_closedBall _ _)
  obtain ⟨A,hA⟩ := hK.isBounded.exists_norm_le
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have hi (t : ℝ) (hs : t ∈ Icc 0 T) : Integrable (fun x => conserved γ (w t x)) (dx L) := by
    refine (integrable_const A).mono'
      ((conserved_smooth γ).continuous.comp_aestronglyMeasurable
        (ht.1 t hs).aestronglyMeasurable) ?_
    filter_upwards [hv t hs] with x hx using hA _ hx
  obtain ⟨D,hD,hl⟩ := ht.2
  refine ⟨hi,C*D,by positivity,?_⟩
  intro s hs t h
  have hm := ((ht.1 t h).sub (ht.1 s hs)).norm
  simp only [Pi.sub_apply] at hm
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hl s hs t h) C.coe_nonneg)
  unfold l1
  rw [← integral_const_mul]
  apply integral_mono_ae ((hi t h).sub (hi s hs)).norm (hm.const_mul _)
  filter_upwards [hv' t h,hv' s hs] with x hx hy using hC.norm_sub_le (hsub hx) (hsub hy)

end Glass.Boundary12
