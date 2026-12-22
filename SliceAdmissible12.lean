import SliceTime12
import SliceDCT12

/-! An entropy criterion from lower bounds at almost every time.
The spatial scale may depend on time and on the test. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace Glass.JumpSign12
variable {γ L T ρ s t : ℝ} {p : State} {U : Path} {ψ : ℝ → ℝ}

def Lower (γ L T : ℝ) (U : Path) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 L →
    (∀ x, 0 ≤ ψ x) → ∀ᵐ t ∂dx T, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h : ℝ in 𝓝[>] 0, -ε ≤ ∫ x, ψ x * fderiv ℝ (entropy γ)
      (rightMean h (U t) x) (meanSlope γ h U t x) ∂dx (L-h)

theorem average_order (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (hu : Conserved γ L T U) (hn : Lower γ L T U)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hupp : tsupport ψ ⊆ Ioo 0 L) (hψb : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) :
    (∫ x, ψ x * entropy γ (U s x) ∂dx L) ≤ (∫ x, ψ x * entropy γ (U t x) ∂dx L) := by
  obtain ⟨B,hB⟩ := rate_bound hg hr hk hb hψ.continuous hc
  have hsub : Ioo s t ⊆ Ioo 0 T := Ioo_subset_Ioo hs.1 ht.2
  have h₀ := hn ψ hψ hc hupp (fun x => (hψb x).1)
  have h₁ := ae_restrict_of_ae_restrict_of_subset hsub h₀
  have hm {h : ℝ} (hh : 0 < h) (hl : h < L) :=
    rate_time hg hT hr hk hb hu hs ht hst hψ.continuous hh hl
  apply sub_nonneg.mp
  refine lower_integral (μ := volume.restrict (Ioo s t)) (B := B)
    (f := rate γ L U ψ) ?_ ?_ h₁ ?_
  · filter_upwards [Ioo_mem_nhdsGT hL] with h hh using (hm hh.1 hh.2).1
  · filter_upwards [Ioo_mem_nhdsGT hL] with h hh
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u h' using
      hB h hh.1 hh.2 u (Ioo_subset_Icc_self (hsub h'))
  have hm' (u) (hu : u ∈ Icc 0 T) :=
    meanValue_tendsto hg hL hr hk (hb.2 u hu) hψ.continuous hc hupp hψb
  apply ((hm' _ ht).sub (hm' _ hs)).congr'
  filter_upwards [Ioo_mem_nhdsGT hL] with h hh using (hm hh.1 hh.2).2.symm

theorem order_of_slice (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (hu : Conserved γ L T U) (hn : Lower γ L T U)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    ∀ᵐ x ∂dx L, entropy γ (U s x) ≤ entropy γ (U t x) := by
  have hi (r) (hr' : r ∈ Icc 0 T) :=
    local_entropy_integrable hg hk (hb.2 r hr').1 (ball_slice hr hb hr')
  suffices h : ∀ᵐ x ∂dx L, 0 ≤ entropy γ (U t x) - entropy γ (U s x) from
    h.mono fun _ hx => sub_nonneg.mp hx
  apply spatial_test ((hi t ht).sub (hi s hs))
  intro ψ hp hpc hps hpn
  obtain ⟨B,hB⟩ := hpc.exists_bound_of_continuous hp.continuous
  let c := (|B|+1)⁻¹
  have hpos : 0 < c := by unfold c; positivity
  let w := fun x => c * ψ x
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul hp
  have hcw : HasCompactSupport w := hpc.mul_left (f := fun _ => c)
  have hsw : tsupport w ⊆ Ioo 0 L :=
    (tsupport_mul_subset_right (f := fun _ => c) (g := ψ)).trans hps
  have hbw (x) : w x ∈ Icc (0:ℝ) 1 := by
    refine ⟨mul_nonneg hpos.le (hpn x),?_⟩
    have h : ψ x ≤ |B|+1 := by
      have h' := hB x
      rw [Real.norm_of_nonneg (hpn x)] at h'
      linarith [le_abs_self B]
    exact (inv_mul_le_iff₀ (by positivity : 0 < |B|+1)).mpr (by simpa using h)
  have he := average_order hg hL hT hr hk hb hu hn hs ht hst hw hcw hsw hbw
  have hψ (r) (hu' : r ∈ Icc 0 T) :
      Integrable (fun x => entropy γ (U r x) * ψ x) (dx L) :=
    (hi r hu').mul_bdd hp.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  have hrew (r) : (∫ x, w x * entropy γ (U r x) ∂dx L) =
      c * (∫ x, entropy γ (U r x) * ψ x ∂dx L) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold w
    ring
  rw [hrew,hrew,mul_le_mul_iff_right₀ hpos] at he
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub (hψ _ ht) (hψ _ hs)]
  exact sub_nonneg.mpr he

theorem admissible_of_slice (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (hm : StripMeasurable L T U) (hw : Conservation γ L T U) (hn : Lower γ L T U) :
    Admissible γ L T U := by
  apply admissible_of_physical_weak hg hL hT hr hk hb hm
  refine ⟨hw,?_⟩
  intro φ hφ hpos
  have hu := conserved hr hk hb hm hw
  let f := fun t x => -entropy γ (U t x)
  have hi : IntegrableOn (Function.uncurry f) (strip L T) :=
    bounded_state_integral (F := fun u => -entropy γ u) hm (strip_ball hr hm hb.2)
      (entropy_measurable γ).neg ((entropy_smooth hg).continuousOn.mono hk).neg
  have h := ordered_weak hT f hi (fun _ hs _ ht hst =>
    (order_of_slice hg hL hT hr hk hb hu hn hs ht hst).mono fun x hx => neg_le_neg hx)
    φ hφ hpos
  simpa only [weak,f,zero_mul,add_zero,neg_mul,integral_neg,neg_nonneg] using h

end Glass.JumpSign12
