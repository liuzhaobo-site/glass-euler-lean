import VelocityPairBound12

/-! Remove the auxiliary smoothing length in the two-window identity.
Only the width of the first window remains in the endpoint error. -/
noncomputable section
open Set Real MeasureTheory Filter Metric
open scoped Topology
namespace Glass.EntropyLocal12

variable {γ L T R h ρ r M J w : ℝ} {U : Path} {p : State}

theorem slab_mono {F : ℝ × ℝ → ℝ}
    (hf : Integrable F (slab L T)) (hn : ∀ z, 0 ≤ F z) (hl : R ≤ L) :
    (∫ t, ∫ x, F (t,x) ∂dx R ∂dx T) ≤ ∫ t, ∫ x, F (t,x) ∂dx L ∂dx T := by
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx R) := by unfold dx; infer_instance
  refine integral_mono_ae (sub_slab hf hl).integral_prod_left hf.integral_prod_left ?_
  filter_upwards [hf.prod_right_ae] with t ht
  exact setIntegral_mono_set ht (Eventually.of_forall fun x => hn (t,x))
    (Eventually.of_forall fun _ hx => Ioo_subset_Ioo le_rfl hl hx)

theorem velocity_square (hg : 1 < γ) (hT : 0 < T)
    (hh : 0 < h) (hR : 0 < R) (hl : R+h < L)
    (hu : Admissible γ L T U) (hb : Budget L T p ρ U) (hr : 0 < ρ)
    (hP : ∀ k, 0 < k → k < L → (∫ t, ∫ x, |P γ k U t x| ∂dx (L-k) ∂dx T) ≤ J) :
    (∫ t, ∫ x, (V h U t x)^2 ∂dx R ∂dx T) ≤
      2*h^2*ρ^2 + 2*h*ρ*J := by
  let F := fun k : ℝ => 2*h*(h+k)*ρ^2 + 2*h*ρ*J + T*(2*ρ*(k*ρ))
  have hc : Continuous F := by unfold F; fun_prop
  have he : F 0 = 2*h^2*ρ^2 + 2*h*ρ*J := by unfold F; ring
  rw [← he]
  have ht : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hc.continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < L-h-R by linarith))] with k hk hk'
  change 0 < k at hk
  change k < L-h-R at hk'
  exact (slab_mono (sub_slab (V_strip hh hr hu hb) (sub_le_self (L-h) hk.le))
    (fun _ => sq_nonneg _) (show R ≤ L-h-k by linarith)).trans
    (velocity_square_pre hg hT hh hk (by linarith) hu hb hr (hP k hk (by linarith)))

def Δ (γ : ℝ) (U : Path) (h : ℝ) (z : ℝ × ℝ) :=
  |pressure γ (U z.1 (z.2+h))-pressure γ (U z.1 z.2)|

def Sq (U : Path) (h : ℝ) (z : ℝ × ℝ) := (V h U z.1 z.2)^2

theorem pressure_change (hh : 0 < h) (hl : R+h ≤ L)
    (hu : Admissible γ L T U)
    (hP : (∫ t, ∫ x, |P γ h U t x| ∂dx (L-h) ∂dx T) ≤ J) :
    Integrable (Δ γ U h) (slab R T) ∧
    (∫ t, ∫ x, Δ γ U h (t,x) ∂dx R ∂dx T) ≤ h*J := by
  have he : Δ γ U h = fun z => h* |P γ h U z.1 z.2| := by
    ext z
    rw [Δ,P,abs_mul,abs_of_pos (inv_pos.mpr hh),mul_inv_cancel_left₀ hh.ne',abs_sub_comm]
  rw [he]
  have hi := (pressure_integrable hu hh).abs.const_mul h
  have hR := le_sub_iff_add_le.mpr hl
  refine ⟨sub_slab hi hR,(slab_mono hi (fun _ => mul_nonneg hh.le (abs_nonneg _)) hR).trans ?_⟩
  simp only [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hP hh.le

end Glass.EntropyLocal12
