import Paper.Sections.MatrixTrialDrift
import Paper.Sections.ReverseEstimates

/-! (9.5) yields the L¹ modulus for conserved variables, with a single
constant uniform over the meshes. -/
open Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Operator Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H J : ℝ} {p : State}

theorem conserved_trial_drift (hg : 1 < γ) (hp : Physical γ p) (hH : 0 ≤ H) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ V ∈ Icc (0:ℝ) δ,
    ∀ {ι : Type} [Fintype ι] {U : Path} {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ}
        {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix},
    TrialSystem γ H V J p U A q c R →
    (∀ᵐ x ∂dx 1, AbsolutelyContinuousOnInterval (fun t => trialZ γ U t x) 0 H) →
    IntegrableOn (fun z => ‖trialPhi q c R z.1 z.2‖) (strip 1 H) →
    IntegrableOn (fun z => ‖compatError (trialZ γ U) (trialPhi q c R) z.1 z.2‖) (strip 1 H) →
    ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, l1 1 (U t) (U s) ≤
      C*V*|t-s| + C*(∫ z in strip 1 H, ‖compatError (trialZ γ U) (trialPhi q c R) z.1 z.2‖) := by
  obtain ⟨r,B,hr,hB,hL⟩ := state_matrix_inverse_lip hg hp
  obtain ⟨K,hK,hG⟩ := label_bounds hg
  obtain ⟨d,C,hd,_,hsize⟩ := trialBound (J := J) hg hp hH
  let P := stateMatrix γ p
  let D := 16*H*‖P‖*K + 8*‖P‖*K
  let M := 4*‖P‖
  have hM : 0 ≤ M := by unfold M; positivity
  have hf (a y : ℝ) (hy : 0 < y) : ∀ᶠ V in 𝓝 (0:ℝ), a*V < y :=
    (show Continuous (fun V : ℝ => a*V) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa))
  have hh : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨δ,hδ,hsmall⟩ := nhds_basis_closedBall.mem_iff.mp ((hf 2 _ hh).and
    ((hf (2*K) _ hh).and ((hf (8*H*K) _ hh).and (hf D _ hr))))
  let W := 1 + B*M + B*M*(4*K)
  have hW : 0 < W := by unfold W; positivity
  refine ⟨min d δ,W,by positivity,hW,?_⟩
  intro V hv ι inst U A q c R sys ha hi he s hs t ht
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hv.2
  obtain ⟨hs',hk,hw,hr'⟩ := hsmall (show V ∈ closedBall (0:ℝ) δ by
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hv.1]
    exact h₂)
  have hz := sys.drift hH hK hv.1 hs'.le (fun N h => (hG N h).1) hk.le hw.le
  have h := matrix_trial_drift sys hs'.le hK (fun N h => (hG N h).1) hM
    (fun u hu x => ((hz u hu).2.2 x).1) ha hi he s hs t ht
  have hu (u) (h : u ∈ Icc 0 H) := ((hsize V ⟨hv.1,h₁⟩ sys u h).2.2 1).1
  have hZ (u) (h : u ∈ Icc 0 H) : Integrable (trialZ γ U u) (dx 1) := by
    have hc : Continuous (trialZ γ U u) :=
      continuous_iff_continuousAt.mpr fun x => (sys.spatial u h x).continuousAt
    exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hcmp := integral_mono ((hu t ht).sub (hu s hs)).norm
    (((hZ t ht).sub (hZ s hs)).norm.const_mul B)
    (fun x => hL _ _ (sys.physical t ht x) (sys.physical s hs x)
      (((hz t ht).2.2 x).2.2.trans hr'.le) (((hz s hs).2.2 x).2.2.trans hr'.le))
  apply hcmp.trans
  simp only [Pi.sub_apply,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h hB.le).trans ?_
  rw [mul_add, ← mul_assoc B _ |t-s|, ← mul_assoc B M, ← mul_assoc B M]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => norm_nonneg _))
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hv.1
    exact le_add_of_nonneg_left (by positivity)
  · unfold W
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))

end Glass
