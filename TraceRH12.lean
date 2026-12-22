import TracePlane12
import Conserved12
import JumpAE12

/-! Blow up the conservative weak equations alone. Neither a
Rankine–Hugoniot hypothesis nor the exclusion of horizontal jumps
is required in the Liu test below. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace Glass.JumpSign12
open New12
variable {γ L T ρ s : ℝ} {p u v : State} {U W : Path} {z : ℝ × ℝ}

theorem zoom_conserved (hu : Conserved γ L T U) (hz : z ∈ strip L T)
    {K : Set State} (hcK : IsCompact K) (hpK : K ⊆ {u | Physical γ u})
    (hk : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, U t x ∈ K) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Conserved γ 2 2 (zoom U z r) ∧
      ∀ t ∈ Icc (0:ℝ) 2, ∀ᵐ x ∂dx 2, zoom U z r t x ∈ K := by
  obtain ⟨⟨ht,ht'⟩,hx,hx'⟩ := hz
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht),mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr ht')),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hx'))] with r hr ha hb' hc hd
  change 0 < r at hr
  have ha' : 0 ≤ z.1-r := (sub_pos.mpr ha).le
  have hb'' : 0 ≤ z.2-r := (sub_pos.mpr hb').le
  have hc' : z.1-r+2*r ≤ T := by change r < T-z.1 at hc; linarith
  have hd' : z.2-r+2*r ≤ L := by change r < L-z.2 at hd; linarith
  have he : r⁻¹ * (2*r) = 2 := by field_simp
  have hi := inv_pos.mpr hr
  have hmem (t : ℝ) (h : t ∈ Icc 0 (r⁻¹*(2*r))) :
      ∀ᵐ x ∂dx (r⁻¹*(2*r)), zoom U z r t x ∈ K := by
    have ht'' : t / r⁻¹ ≤ 2*r := (div_le_iff₀ hi).mpr (by rw [mul_comm]; exact h.2)
    have ht₀ : z.1-r+t/r⁻¹ ∈ Icc 0 T :=
      ⟨add_nonneg ha' (div_nonneg h.1 hi.le), (add_le_add le_rfl ht'').trans hc'⟩
    exact scale_ae (P := fun x => U (z.1-r+t/r⁻¹) (z.2-r+x) ∈ K) hi
      (crop_ae (P := fun x => U (z.1-r+t/r⁻¹) x ∈ K) hb'' hd' (hk _ ht₀))

  have hsub : cropRect (z.1-r) (z.2-r) (2*r) (2*r) ⊆ strip L T :=
    Set.prod_mono (Ioo_subset_Ioo ha' hc') (Ioo_subset_Ioo hb'' hd')
  have hzoom := dilation_measurable (U := crop U (z.1-r) (z.2-r)) hr
    ((hu.1.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_quasiMeasurePreserving
      (crop_rect_preserving _ _ _ _).quasiMeasurePreserving)
  have hcon : Conservation γ (r⁻¹*(2*r)) (r⁻¹*(2*r)) (zoom U z r) := by
    intro i φ hφ
    have hp := dilate_test hi hφ
    have hq := crop_test hp (z.1-r) (z.2-r)
    unfold zoom
    rw [dilate_weak hi _ _ _ hφ, crop_weak ha' hb'' hc' hd' hp,
      hu.2.2 i _ ⟨hq.1,hq.2.1,hq.2.2.trans hsub⟩,mul_zero]
  rw [he] at hcon hmem
  exact ⟨⟨hzoom,⟨K,hcK,hpK,hmem⟩,hcon⟩,hmem⟩

theorem conserved_tangent (hu : Conserved γ L T U)
    (hz : z ∈ strip L T) (ht : Tangent U z W) : Conservation γ 2 2 W := by
  obtain ⟨K,hc,hk,hmem⟩ := hu.2.1
  obtain ⟨r,hr,ha⟩ := TendstoInMeasure.exists_seq_tendsto_ae' ht
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hr.eventually (zoom_conserved hu hz hc hk hmem))
  let V := fun n : ℕ => zoom U z (r (n+m))
  have hv (n : ℕ) : Conserved γ 2 2 (V n) := (hm (n+m) (Nat.le_add_left _ _)).1
  have hf (n : ℕ) : ∀ᵐ y ∂volume.restrict (strip 2 2), V n y.1 y.2 ∈ K :=
    (hv n).strip_mem hc.measurableSet (hm (n+m) (Nat.le_add_left _ _)).2
  have ht' : ∀ᵐ y ∂volume.restrict (strip 2 2),
      Tendsto (fun n => V n y.1 y.2) atTop (𝓝 (W y.1 y.2)) := by
    filter_upwards [ha] with y hy
    exact hy.comp (tendsto_add_atTop_nat m)
  intro i φ hφ
  let E := fun u : State => u i
  let Q := fun u : State => flux γ u i
  have he : Continuous E := (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous
  have hq : ContinuousOn Q K := (he.comp_continuousOn (flux_smooth γ).continuousOn).mono hk
  have hd (v : ℝ × ℝ) : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn he.continuousOn
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hq
  obtain ⟨C,hC⟩ := (hφ.2.1.fderiv_apply ℝ (1,0)).exists_bound_of_continuous (hd (1,0))
  obtain ⟨D,hD⟩ := (hφ.2.1.fderiv_apply ℝ (0,1)).exists_bound_of_continuous (hd (0,1))
  have : IsFiniteMeasure (volume.restrict (strip 2 2)) := by
    rw [Measure.volume_eq_prod,strip,← Measure.prod_restrict]
    infer_instance
  have hlim : Tendsto (fun n => weak 2 2 (V n) E Q φ) atTop (𝓝 (weak 2 2 W E Q φ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => A*C+B*D) _
      (integrable_const _)
    · intro n
      filter_upwards [hf n] with y hy
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul]
      exact add_le_add
        (mul_le_mul (hA _ hy) (hC y) (norm_nonneg _) ((norm_nonneg _).trans (hA _ hy)))
        (mul_le_mul (hB _ hy) (hD y) (norm_nonneg _) ((norm_nonneg _).trans (hB _ hy)))
    · filter_upwards [ht',ae_all_iff.mpr hf] with y hy hy'
      have hw := hc.isClosed.mem_of_tendsto hy (Eventually.of_forall hy')
      have hwithin := tendsto_nhdsWithin_iff.mpr ⟨hy,Eventually.of_forall hy'⟩
      exact ((he.continuousAt.tendsto.comp hy).mul_const _).add
        (((hq _ hw).tendsto.comp hwithin).mul_const _)
    intro n
    have hQ : Measurable Q := he.measurable.comp (flux_measurable γ)
    exact (((he.measurable.comp_aemeasurable (hv n).1.aemeasurable).mul
      (hd (1,0)).aemeasurable).add ((hQ.comp_aemeasurable (hv n).1.aemeasurable).mul
      (hd (0,1)).aemeasurable)).aestronglyMeasurable
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((hv n).2.2 i φ hφ).symm))

theorem conserved_rh (ha : Conserved γ L T U) (hz : z ∈ strip L T)
    (hj : Tangent U z (frontPath s (1-s) u v)) :
    s • (v-u) = flux γ v - flux γ u := by
  obtain ⟨φ,hφ,hn,he⟩ := centre_test
  have hpos := line_pos hφ hn he (fun t => (t,1-s+s*t)) (by fun_prop)
    (by simp) (fun _ hy => hy.1)
  have h₂ : (0:ℝ) < 2 := by norm_num
  ext i
  have hi := conserved_tangent ha hz hj i φ hφ
  rw [front_weak h₂ h₂ hφ,const_zero hφ,zero_add,mul_eq_zero] at hi
  change s * (v i-u i) = flux γ v i - flux γ u i
  linarith only [hi.resolve_right hpos.ne']

theorem conserved_horizontal (ha : Conserved γ L T U) (hz : z ∈ strip L T)
    (hj : Tangent U z (horizontal u v)) : u = v := by
  obtain ⟨ψ,hψ,hn,he⟩ := centre_test
  have hp := line_pos hψ hn he (fun x => (1,x)) (by fun_prop) rfl (fun _ hy => hy.2)
  ext i
  have h := conserved_tangent ha hz hj i ψ hψ
  rw [horizontal_weak hψ,integral_const_mul,neg_eq_zero,mul_eq_zero] at h
  exact (sub_eq_zero.mp (h.resolve_right hp.ne')).symm

/-- Only Liu's scalar speed comparison is imposed at the moving jumps.
The displayed Euclidean Hausdorff measure uses the entire plane. -/
def LiuOnly (γ L T : ℝ) (U : Path) : Prop :=
  ∀ᵐ z ∂lengthOn univ, z ∈ strip L T →
    ∀ (u v : State) (s : ℝ), Physical γ u → Physical γ v → u ≠ v → s ≠ 0 →
      Tangent U z (frontPath s (1-s) u v) →
      Liu γ u s (Real.log (pressure γ v) - Real.log (pressure γ u))

theorem liu_only_iff (hu : Conserved γ L T U) : LiuAE γ L T U ↔ LiuOnly γ L T U := by
  constructor
  · intro h
    filter_upwards [h] with z hz hi u v s hl hr hne hs ht
    exact ((hz hi).2 u v s hl hr hne ht).2.resolve_left hs
  intro h
  filter_upwards [h] with z hz hi
  refine ⟨fun _ _ => conserved_horizontal hu hi,?_⟩
  intro u v s hl hr hne ht
  exact ⟨conserved_rh hu hi ht,or_iff_not_imp_left.mpr fun hs => hz hi _ _ _ hl hr hne hs ht⟩

end Glass.JumpSign12
