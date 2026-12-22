import Next.SliceVelocity
import Next.InitialTotal
import Paper.Sections.MeanDrift

/-! §8.4. A partial solution cannot exit through the centre coordinates.
Project the actual rate onto both moving families in their maximum norm. -/
open Set Metric MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b M B r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

theorem SpeedRange.prefix_centres (h : SpeedRange γ r δ C K D)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hH : 512 ≤ H)
    (hB : B ≤ δ) {G : SourceField c b σ} {p : Branch c b σ}
    {t : ℝ} {u : ℝ → EState H N n} (ht : t ∈ Icc 0 H) (h₀ : u 0 = initialState γ σ p)
    (ha : AbsolutelyContinuousOnInterval u 0 t)
    (hm : ∀ s ∈ Icc 0 t, u s ∈ massRegion γ M B r H N n)
    (hs : PrefixSteps (sampled H₀ hw (centreField γ H₀ φ G)) p u t) :
    (u t).1 ∈ ball 0 (4*H) := by
  let A : EState H N n →L[ℝ] ((Fin (count H N n) → ℝ) × (TrialLabels H N n → ℝ)) :=
    ContinuousLinearMap.fst ℝ _ _
  have hd : ∀ᵐ s ∂volume.restrict (Icc 0 t), ‖deriv (A ∘ u) s‖ ≤ 3/2 := by
    have he := (prefixSteps_iff hw.1 ht.2).mp hs
    rw [← restrict_Ioo_eq_restrict_Icc] at he ⊢
    filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with s hx hst
    have hs' : s ∈ Ico 0 H := ⟨hst.1.le,hst.2.trans_le ht.2⟩
    obtain ⟨j,hj⟩ := launchTime_step hw.1 hs'
    have he' : s < launchEnd j := by
      rw [(launchEnd_spec hw.1 j).1]
      exact lt_min hs'.2 hj.2
    rw [(A.hasFDerivAt.comp_hasDerivAt s hx).deriv,actualRate_eq hw.1 (j := j) ⟨hj.1,he'⟩]
    have hv := hm s ⟨hst.1.le,hst.2.le⟩
    have hb := h.velocity_bound hg hc hφ hw.1 (leftStart σ p) (meshCenter N)
      (principalSet H N n) (TrialLabels.table H N n).time (launchTime j)
      (pattern H₀ (meshWidth 0 N) (leftStart σ p) s) s (u s) (hv.2.1.trans hB) hv.2.2
    have hpos : (0:ℝ) ≤ 3/2 := by norm_num
    rw [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg hpos,pi_norm_le_iff_of_nonneg hpos]
    constructor
    · intro i
      rw [Real.norm_eq_abs]
      exact hb (la i)
    · intro i
      rw [Real.norm_eq_abs]
      exact hb (ld i)
  have hb := ac_drift ht.1 (A.lipschitzWith.comp_absolutelyContinuousOnInterval ha) hd
  change ‖(u t).1 - (u 0).1‖ ≤ (3/2) * (t-0) at hb
  rw [h₀] at hb
  rw [mem_ball,dist_zero_right]
  refine (norm_le_norm_sub_add (u t).1 (initialState γ σ p).1).trans_lt ?_
  linarith only [hb,initial_centres_le (γ := γ) hH p,ht.2,hH]

end Glass.LeafTable
