import Next.PrefixCentres

/-! §8.4. On an arbitrary solution prefix the moving centres have
the same speed bands and common Lipschitz constant as on a full slab. -/
open Set MeasureTheory
open scoped NNReal Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

private theorem ac_speed_lip {t : ℝ} {X : ℝ → ℝ} {i : SpeedBand}
    (ha : AbsolutelyContinuousOnInterval X 0 t) (hv : InSpeedBand t i X) :
    LipschitzOnWith 2 X (Icc 0 t) := by
  have hd : ∀ᵐ s ∂volume.restrict (Icc 0 t), ‖deriv X s‖ ≤ 2 := by
    filter_upwards [hv] with s hs
    obtain ⟨v,hv,hx⟩ := hs
    rw [hx.deriv,Real.norm_eq_abs,abs_le]
    cases i <;> simp only [SpeedBand.range,mem_Icc,mem_singleton_iff] at hv <;>
      constructor <;> linarith
  have he (x y : ℝ) (hx : x ∈ Icc 0 t) (hy : y ∈ Icc 0 t) (hxy : x ≤ y) :
      ‖X y - X x‖ ≤ 2*(y-x) := by
    have hsub : Icc x y ⊆ Icc 0 t := Icc_subset_Icc hx.1 hy.2
    have hm : uIcc x y ⊆ uIcc 0 t := by rwa [uIcc_of_le hxy,uIcc_of_le (hx.1.trans hx.2)]
    exact ac_drift hxy (ha.mono hm) (ae_restrict_of_ae_restrict_of_subset hsub hd)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [NNReal.coe_ofNat]
  rcases le_total y x with h|h
  · rw [dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact he y x hy hx h
  · rw [dist_comm,dist_comm x y,dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact he x y hx hy h

variable {H γ c b M B r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

theorem SpeedRange.prefix_speeds (h : SpeedRange γ r δ C K D)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (_hH : 512 ≤ H)
    (hB : B ≤ δ) {G : SourceField c b σ} {p : Branch c b σ}
    {t : ℝ} {u : ℝ → EState H N n} (ht : t ∈ Icc 0 H) (_h₀ : u 0 = initialState γ σ p)
    (ha : AbsolutelyContinuousOnInterval u 0 t)
    (hm : ∀ s ∈ Icc 0 t, u s ∈ massRegion γ M B r H N n)
    (hs : PrefixSteps (sampled H₀ hw (centreField γ H₀ φ G)) p u t) :
    (∀ i, LipschitzOnWith 2 (fun s => (u s).1.1 i) (Icc 0 t) ∧
      InSpeedBand t .a (fun s => (u s).1.1 i)) ∧
    (∀ i, LipschitzOnWith 2 (fun s => (u s).1.2 i) (Icc 0 t) ∧
      InSpeedBand t .d (fun s => (u s).1.2 i)) := by
  let F := sampled H₀ hw (centreField γ H₀ φ G)
  have hd : ∀ᵐ s ∂volume.restrict (Icc 0 t), u s ∈ massRegion γ M B r H N n ∧
      ∃ j, HasDerivAt u (F j p (u (launchTime j)) s (u s)) s := by
    have he := (prefixSteps_iff hw.1 ht.2).mp hs
    rw [← restrict_Ioo_eq_restrict_Icc] at he ⊢
    filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with s hx hst
    have hs' : s ∈ Ico 0 H := ⟨hst.1.le,hst.2.trans_le ht.2⟩
    obtain ⟨j,hj⟩ := launchTime_step hw.1 hs'
    have he' : s < launchEnd j := by
      rw [(launchEnd_spec hw.1 j).1]
      exact lt_min hs'.2 hj.2
    rw [actualRate_eq hw.1 (j := j) ⟨hj.1,he'⟩] at hx
    exact ⟨hm s ⟨hst.1.le,hst.2.le⟩,j,hx⟩
  constructor
  · intro i
    have hv : InSpeedBand t .a (fun s => (u s).1.1 i) := by
      filter_upwards [hd] with s hh
      obtain ⟨hm',j,hj⟩ := hh
      refine ⟨_,?_,aCenter_hasDerivAt i hj⟩
      have hb := h.left hg hc hφ hw.1 (leftStart σ p) (meshCenter N) (principalSet H N n)
        (pattern H₀ (meshWidth 0 N) (leftStart σ p) s) s (u s) (hm'.2.1.trans hB) hm'.2.2 i
      rw [sub_eq_add_neg] at hb
      exact ((SpeedBand.acoustic (Or.inl rfl) hb).resolve_right (by norm_num)).2
    exact ⟨ac_speed_lip ((aCenterCLM (κ := TrialLabels H N n) (ν := Fin (10*N)) i).lipschitzWith
      |>.comp_absolutelyContinuousOnInterval ha) hv,hv⟩
  · intro i
    have hv : InSpeedBand t .d (fun s => (u s).1.2 i) := by
      filter_upwards [hd] with s hh
      obtain ⟨hm',j,hj⟩ := hh
      refine ⟨_,?_,dCenter_hasDerivAt i hj⟩
      have hb := h.right hg hc hφ hw.1 (leftStart σ p) (meshCenter N) (principalSet H N n)
        (TrialLabels.table H N n).time (launchTime j) s (u s) (hm'.2.1.trans hB) hm'.2.2 i
      exact ((SpeedBand.acoustic (Or.inr rfl) hb).resolve_left (by norm_num)).2
    exact ⟨ac_speed_lip ((dCenterCLM (ι := Fin (count H N n)) (ν := Fin (10*N)) i).lipschitzWith
      |>.comp_absolutelyContinuousOnInterval ha) hv,hv⟩

end Glass.LeafTable
