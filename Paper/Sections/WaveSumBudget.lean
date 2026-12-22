import Paper.Sections.WaveSum
import Paper.Sections.CutBudget

/-! §9.3. Integrate the sum of frozen a-family bounds. All constants
are independent of the labels, the number of generations and the grid. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H C V D : ℝ} {H₀ : ℝ → ℝ} {L N n : ℕ} {κ ν : Type}
  [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H}

theorem waveSumCost_nonneg (hC : 0 ≤ C) {t : ℝ} (ht : t ∈ Icc 0 H) :
    0 ≤ waveSumCost γ F H₀ C t := by
  have hn := F.a.nonneg_total ht
  have he := add_nonneg (sweptCost_nonneg F.a F.d (meshWidth 0 N) ht)
    (sweptCost_nonneg F.a F.k (meshWidth 0 N) ht)
  have hw : 0 ≤ meshWidth 0 N := by unfold meshWidth; positivity
  exact mul_nonneg hC (add_nonneg
    (add_nonneg (mul_nonneg hw hn) (mul_nonneg (mul_nonneg (by norm_num) hn) he))
    (Finset.sum_nonneg fun i _ => mul_nonneg (F.a.pos i t ht) (norm_nonneg _)))

theorem wave_sum_integral (hH : 0 ≤ H) (hC : 0 < C) (hD : 0 < D) (hV : 0 ≤ V)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hs : SharedSpeed F.a H₀ (meshWidth 0 N))
    (ha : F.a.total H ≤ 2*V) (hd : F.d.total H ≤ 2*V) (hk : F.k.total H ≤ 2*V) :
    let w := meshWidth 0 N
    let g := cutGapSum γ (groupWeight H₀ w (fun i => F.a.X i 0)) (fun s i => F.a.m i s)
    IntegrableOn g (Ioo 0 H) → (∫ t in Ioo 0 H, g t) ≤ D*√w*V^3 →
    IntegrableOn (waveSumCost γ F H₀ C) (Ioo 0 H) ∧
      (∫ t in Ioo 0 H, waveSumCost γ F H₀ C t) ≤
        C * (2*H + 20 + D) * (w*V + w*V^2 + √w*V^3) := by
  intro w g hi hg
  let E := fun t => sweptCost F.a F.d w t + sweptCost F.a F.k w t
  obtain ⟨hiE,hE⟩ := swept_tube_pair F.a F.d F.k hH hw hs.2.1 hd hk
  have hE' (t) (ht : t ∈ Icc 0 H) : 0 ≤ E t :=
    add_nonneg (sweptCost_nonneg F.a F.d w ht) (sweptCost_nonneg F.a F.k w ht)
  let u := fun t => w * (2*V) + 5 * (2*V) * E t + g t
  have h₀ : IntegrableOn (fun _ => w * (2*V)) (Ioo 0 H) := integrable_const _
  have h₁ : IntegrableOn (fun t => 5 * (2*V) * E t) (Ioo 0 H) := hiE.const_mul (5 * (2*V))
  have h₂ : IntegrableOn (fun t => w * (2*V) + 5 * (2*V) * E t) (Ioo 0 H) := h₀.add h₁
  have hu : IntegrableOn u (Ioo 0 H) := (h₀.add h₁).add hi
  have hdom : ∀ᵐ t ∂volume.restrict (Ioo 0 H), waveSumCost γ F H₀ C t ≤ C * u t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
    have ht'' := (F.a.before_total ht').trans ha
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left ht'' hw.1.le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht'' (by norm_num : (0:ℝ) ≤ 5))
        (hE' t ht'))) le_rfl) hC.le
  have hf : IntegrableOn (waveSumCost γ F H₀ C) (Ioo 0 H) := by
    have hm := (F.a.continuous_total.integrableOn_Icc
      (μ := volume)).mono_set Ioo_subset_Icc_self
    apply (hu.const_mul C).mono' _ _
    · exact (((hm.aestronglyMeasurable.const_mul w).add
        ((hm.aestronglyMeasurable.const_mul 5).mul hiE.aestronglyMeasurable)).add
          hi.aestronglyMeasurable).const_mul _
    filter_upwards [hdom,ae_restrict_mem measurableSet_Ioo] with t ht hmt
    rwa [Real.norm_of_nonneg (waveSumCost_nonneg hC.le (Ioo_subset_Icc_self hmt))]
  refine ⟨hf, (integral_mono_ae hf (hu.const_mul C) hdom).trans ?_⟩
  have hw' : 0 < w := hw.1
  rw [integral_const_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  unfold u
  rw [integral_add h₂ hi,integral_add h₀ h₁,setIntegral_const,
    Real.volume_real_Ioo_of_le hH,sub_zero,smul_eq_mul,integral_const_mul]
  refine (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 5*(2*V)))) hg).trans ?_
  change H*(w*(2*V)) + 5*(2*V)*(2*w*V) + D*√w*V^3 ≤ _
  let K := 2*H + 20 + D
  calc
    _ = 2*H*(w*V) + 20*(w*V^2) + D*(√w*V^3) := by ring
    _ ≤ K*(w*V) + K*(w*V^2) + K*(√w*V^3) := by
      refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (mul_le_mul_of_nonneg_right ?_ (by positivity)))
        (mul_le_mul_of_nonneg_right ?_ (by positivity)) <;> unfold K <;> linarith
    _ = _ := by rw [← mul_add,← mul_add]

theorem wave_sum_budget (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀) (hC : 0 < C) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H}, F.Valid γ (reference γ) c b →
      meshWidth 0 N ∈ Ioc (0:ℝ) (1/16) → SharedSpeed F.a H₀ (meshWidth 0 N) →
      let V := bandsMass F.a F.d F.k 0
      let w := meshWidth 0 N
      IntegrableOn (waveSumCost γ F H₀ C) (Ioo 0 H) ∧
        (∫ t in Ioo 0 H, waveSumCost γ F H₀ C t) ≤
          K * (w*V + w*V^2 + √w*V^3) := by
  obtain ⟨η,_,hη,_,htr⟩ := trial_conclusion hg (show reference γ 1 = 0 from rfl) hH
  obtain ⟨D,hD,hcut⟩ := cut_bound hg hc
  refine ⟨min (1/22) (η/11),C*(2*H+20+D),by positivity,by positivity,?_⟩
  intro b hb c hc' κ ν _ _ L N n F hv hw hs V w
  obtain ⟨hb',hbη⟩ := le_min_iff.mp hb.2
  have h₀ : V ≤ 11*b := by
    have he := (hv.init.bounds ⟨hb.1.le,by linarith only [hb']⟩ hc'.2).2
    norm_num at he
    exact he
  have ht := left_mem_Icc.mpr hH
  have hV : 0 ≤ V := add_nonneg
    (add_nonneg (F.a.nonneg_total ht) (F.d.nonneg_total ht)) (F.k.nonneg_total ht)
  have ha := (MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk).1
  have ht' := (htr V ⟨hV,by linarith only [h₀,hbη]⟩ hv.motion ha hv.eq le_rfl).2.1.bands
  obtain ⟨_,_,hi,hd⟩ := hcut w hw.1 V H (by linarith only [h₀,hb']) hH
    (orderedGap (fun i => F.a.X i 0)) F.a ht'.ta
  exact wave_sum_integral hH hC hD hV hw hs ht'.ta ht'.td ht'.tk hi hd

theorem wave_sum_width : ∀ᶠ N : ℕ in atTop, meshWidth 0 N ∈ Ioc (0:ℝ) (1/16) := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨mesh_width_pos 0 (by omega),?_⟩
  unfold meshWidth
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num
  linarith

end Glass
