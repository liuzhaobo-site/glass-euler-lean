import GraphLimit12
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace Glass.Evolution12.Run.Graph
open New12
variable {γ H κ L : ℝ} {K : Set (ℝ × ℝ × ℝ)} {Γ : ℝ → ℝ}

theorem amplitude (hg : 1 < γ) (hK : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {H κ : ℝ} {Γ : ℝ → ℝ} {U : Path},
      Tracked γ H K Γ κ U → ∀ t ∈ Icc (0:ℝ) 8, ∀ x,
        U t x ∈ closedBall (reference γ) (D*H) := by
  obtain ⟨D,hD,hd⟩ := Swept.jump_bound hg hK
  refine ⟨D,hD,?_⟩
  rintro H κ Γ U ⟨G,ι,_,_,X,δ,B,C,M,m,r,hr,he,_⟩ t ht x
  obtain ⟨k,hk,ht'⟩ := he.cover t ht
  obtain ⟨ho,heq⟩ := (he.2.2.2.2 k hk).1 t ht'
  let P := fun w : State => ‖w-reference γ‖
  have hz : slabState γ (G.b k) (G.b k).m = reference γ := by
    rw [slabState,(r.tails k hk).2]
    exact (he.2.2.2.2 k hk).2.2.2.2.1
  rw [mem_closedBall,dist_eq_norm,heq]
  change P (slabProfile γ (G.b k) t x) ≤ _
  rw [slab_reconstruction γ _ P _ ho,slabSum,hz,show P (reference γ) = 0 by simp [P],zero_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((r.mass_bounds k hk).1.trans hr) hD.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hb := hd j (r.accuracy k hk j)
  unfold front
  split
  · rw [mul_one]
    unfold slabJump P
    refine (le_abs_self _).trans ?_
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right,norm_sub_rev]
    exact hb
  rw [mul_zero]
  exact mul_nonneg hD.le (sizes _).1

theorem Tracked.integrable {U : Path} (h : Tracked γ H K Γ κ U)
    (hm : Measurable Γ) (hi : ∀ x ∈ Ioo 0 L, Γ x ∈ Icc 0 8) :
    Integrable (graphTrace Γ U) (dx L) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,he,_⟩ := h
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  exact eval_integrable he hm measurable_id
    ((show ∀ᵐ x ∂dx L, x ∈ Ioo 0 L from ae_restrict_mem measurableSet_Ioo).mono hi)

theorem trace_complete (hg : 1 < γ) (hK : IsCompact K)
    (hk : 0 < κ) (hH : 0 ≤ H) (hm : Measurable Γ) (hi : ∀ x ∈ Ioo 0 L, Γ x ∈ Icc 0 8)
    {U : ℕ → Path} (hU : ∀ n, Tracked γ H K Γ κ (U n))
    (hc : Tendsto (fun n : ℕ × ℕ => ∫ t in Ioo (0:ℝ) 8, l1 L (U n.1 t) (U n.2 t))
      atTop (𝓝 0)) :
    ∃ f : Profile, Integrable f (dx L) ∧
      Tendsto (fun n => l1 L (graphTrace Γ (U n)) f) atTop (𝓝 0) := by
  have h := stability (U := fun n : ℕ × ℕ => U n.1) (V := fun n => U n.2)
    hg hK hk hH hm hi (Eventually.of_forall fun n => hU n.1)
      (Eventually.of_forall fun n => hU n.2) hc
  let A := fun n => graphTrace Γ (U n)
  have ha (n) : Integrable (A n) (dx L) := (hU n).integrable hm hi
  let y := fun n => (ha n).toL1 (A n)
  have he (n) : y n =ᵐ[dx L] A n := (ha n).coeFn_toL1
  have hc' : CauchySeq y := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    apply h.congr'
    filter_upwards with n
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [he n.1,he n.2] with x hx hy
    rw [dist_eq_norm,hx,hy]
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hc'
  refine ⟨f,L1.integrable_coeFn f,?_⟩
  have ht := hf.dist (tendsto_const_nhds (x := f))
  rw [dist_self] at ht
  apply ht.congr'
  filter_upwards with n
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [he n] with x hx
  rw [dist_eq_norm,hx]

theorem trace_range (hg : 1 < γ) (hK : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {H κ L : ℝ} {Γ : ℝ → ℝ} {U : ℕ → Path} {f : Profile},
      Measurable Γ → (∀ x ∈ Ioo 0 L, Γ x ∈ Icc 0 8) →
      (∀ n, Tracked γ H K Γ κ (U n)) → Integrable f (dx L) →
      Tendsto (fun n => l1 L (graphTrace Γ (U n)) f) atTop (𝓝 0) →
      ∀ᵐ x ∂dx L, f x ∈ closedBall (reference γ) (D*H) ∧
        ∀ n, graphTrace Γ (U n) x ∈ closedBall (reference γ) (D*H) := by
  obtain ⟨D,hD,ha⟩ := amplitude hg hK
  refine ⟨D,hD,?_⟩
  intro H κ L Γ U f hm hi hU hf ht
  let A := fun n => graphTrace Γ (U n)
  have hc : TendstoInMeasure (dx L) A atTop f := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
    have h := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have hi' := ((hU n).integrable hm hi).sub hf
    exact (ofReal_integral_norm_eq_lintegral_enorm hi').trans
      (eLpNorm_one_eq_lintegral_enorm hi'.aestronglyMeasurable).symm
  obtain ⟨σ,_,hσ⟩ := hc.exists_seq_tendsto_ae
  filter_upwards [hσ,show ∀ᵐ x ∂dx L, x ∈ Ioo 0 L from ae_restrict_mem measurableSet_Ioo]
    with x hx hx'
  have hr (n) := ha (hU n) (Γ x) (hi x hx') x
  exact ⟨isClosed_closedBall.mem_of_tendsto hx (Eventually.of_forall fun n => hr (σ n)),hr⟩

end Glass.Evolution12.Run.Graph
