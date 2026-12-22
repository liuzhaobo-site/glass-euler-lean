import Paper.Sections.BandIncrements

/-! Fixed precision time regularity, uniform in the space variable. -/
open Set
open scoped NNReal Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only the scalar factor varies with the external parameter. -/
theorem uniform_slice_smul {f : ℝ → ℝ → ℝ} {g : ℝ → E} {A B : ℝ≥0} {C : ℝ}
    (hf : ∀ x, LipschitzOnWith A (f x) (Icc 0 H))
    (hb : ∀ x, ∀ t ∈ Icc 0 H, ‖f x t‖ ≤ C)
    (hg : LipschitzOnWith B g (Icc 0 H)) :
    ∃ J : ℝ≥0, ∀ x, LipschitzOnWith J (fun t => f x t • g t) (Icc 0 H) := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨C.toNNReal * B + A * D.toNNReal,?_⟩
  intro x
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  have hu := (hf x).dist_le_mul s hs t ht
  have hv := hg.dist_le_mul s hs t ht
  rw [dist_eq_norm] at hu hv ⊢
  have hc := (hb x s hs).trans (Real.le_coe_toNNReal C)
  have hd := (hD t ht).trans (Real.le_coe_toNNReal D)
  rw [show f x s • g s - f x t • g t =
    f x s • (g s - g t) + (f x s - f x t) • g t by
      rw [smul_sub,sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mul]
  exact (add_le_add (mul_le_mul hc hv (norm_nonneg _) (by positivity))
    (mul_le_mul hu hd (norm_nonneg _) (by positivity))).trans_eq (by ring)

theorem compact_slice_smul {f : ℝ → ℝ} {g : ℝ → E} {A B : ℝ≥0}
    (hf : LipschitzOnWith A f (Icc 0 H)) (hg : LipschitzOnWith B g (Icc 0 H)) :
    ∃ J : ℝ≥0, LipschitzOnWith J (fun t => f t • g t) (Icc 0 H) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨J,hJ⟩ := uniform_slice_smul (f := fun _ => f) (fun _ => hf) (fun _ => hC) hg
  exact ⟨J,hJ 0⟩

omit [NormedSpace ℝ E] in
theorem slice_sum_lip {ι : Type} [Fintype ι] {f : ι → ℝ → E} {K : ι → ℝ≥0}
    (hf : ∀ i, LipschitzOnWith (K i) (f i) (Icc 0 H)) :
    LipschitzOnWith (∑ i, K i) (fun t => ∑ i, f i t) (Icc 0 H) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  rw [dist_eq_norm,← Finset.sum_sub_distrib,NNReal.coe_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← dist_eq_norm]
  exact (hf i).dist_le_mul s hs t ht

variable {ι κ ν : Type}

theorem TrialBand.SmoothLabels.slice_lip {j : SpeedBand} {F : TrialBand ι j H}
    (h : F.SmoothLabels) (l : ι) {R : ℝ → GasMatrix} {K : ℝ≥0}
    (hR : LipschitzOnWith K R (Icc 0 H)) :
    ∃ J : ℝ≥0, ∀ x, LipschitzOnWith J
      (fun t => F.labelDensity t x l • R t) (Icc 0 H) := by
  obtain ⟨A,hA⟩ := h.mass l
  obtain ⟨B,hB⟩ := h.shape l
  obtain ⟨C,hC⟩ := (F.compact l).exists_bound_of_continuous (F.shape l)
  obtain ⟨D,hD⟩ := compact_slice_smul hA hR
  have hu (x) : LipschitzOnWith (B * F.A l) (fun t => F.φ l (x - F.X l t)) (Icc 0 H) := by
    have hl : LipschitzOnWith (F.A l) (fun t => x - F.X l t) (Icc 0 H) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro s hs t ht
      rw [dist_sub_left]
      exact (F.lip l).dist_le_mul s hs t ht
    exact hB.comp_lipschitzOnWith hl
  obtain ⟨J,hJ⟩ := uniform_slice_smul hu (fun _ _ _ => hC _) hD
  refine ⟨J,fun x => ?_⟩
  simpa only [TrialBand.labelDensity,smul_smul,mul_comm] using hJ x

variable [Fintype ι] [Fintype κ] [Fintype ν]
  {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
  {R : ℝ → Labels ι κ ν → GasMatrix}

theorem slice_lipschitz (ha : a.SmoothLabels) (hd : d.SmoothLabels) (hk : k.SmoothLabels)
    (hR : ∀ e, ∃ B : ℝ≥0, LipschitzOnWith B (fun t => R t e) (Icc 0 H)) :
    ∃ J : ℝ≥0, ∀ x, LipschitzOnWith J
      (fun t => mixR (fun e => bandsQ a d k t e x) (R t)) (Icc 0 H) := by
  have he (e : Labels ι κ ν) : ∃ J : ℝ≥0, ∀ x, LipschitzOnWith J
      (fun t => bandsQ a d k t e x • R t e) (Icc 0 H) := by
    obtain ⟨_,h⟩ := hR e
    rcases e with (l|i)|r
    · exact ha.slice_lip l h
    · exact hd.slice_lip i h
    · exact hk.slice_lip r h
  choose J hJ using he
  exact ⟨∑ e, J e,fun x => slice_sum_lip (f := fun e t => bandsQ a d k t e x • R t e)
    (fun e => hJ e x)⟩

theorem slice_continuous (a : TrialBand ι .a H) (d : TrialBand κ .d H)
    (k : TrialBand ν .k H) (R : ℝ → Labels ι κ ν → GasMatrix) {t : ℝ} (ht : t ∈ Icc 0 H) :
    Continuous (fun x => mixR (fun e => bandsQ a d k t e x) (R t)) :=
  continuous_finsetSum _ fun e _ => (bandsQ_spec a d k ht e).1.smul continuous_const

end Glass
