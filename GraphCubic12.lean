import Next.RecordedGain
import Paper.Sections.SpaceScale

/-! Cubic bound in the limit without assuming BV estimates for the
traces. Only their integrability and physical range are used. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace Glass.Evolution12.Run.Graph

def RangeBound (L : ℝ) (p : State) (ρ : ℝ) (f : Profile) :=
  Integrable f (dx L) ∧ ∀ᵐ x ∂dx L, f x ∈ closedBall p ρ

theorem RangeBound.normalized {L ρ : ℝ} {p : State} {f : Profile}
    (hf : RangeBound L p ρ f) (hL : 0 < L) : RangeBound 1 p ρ (fun y => f (L*y)) := by
  have hi : Integrable f (Measure.map (fun x : ℝ => x/L⁻¹) (dx (L⁻¹*L))) := by
    rw [scale_dx (inv_pos.mpr hL)]
    exact hf.1.smul_measure ENNReal.ofReal_ne_top
  have hx (x : ℝ) : x/L⁻¹ = L*x := by rw [div_inv_eq_mul,mul_comm]
  constructor
  · simpa only [Function.comp_def,inv_mul_cancel₀ hL.ne',hx] using
      hi.comp_measurable (measurable_id.div_const _)
  · simpa only [inv_mul_cancel₀ hL.ne',hx] using scale_ae (inv_pos.mpr hL) hf.2

theorem amplitude_entropy {γ L ρ : ℝ} {p : State} {f : Profile} {g : ℕ → Profile}
    (hg : 1 < γ) (hL : 0 < L) (_hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hf : RangeBound L p ρ f) (hv : ∀ n, RangeBound L p ρ (g n))
    (ht : Tendsto (fun n => l1 L (g n) f) atTop (𝓝 0)) :
    let E := fun n y => entropy γ (g n (L*y)) - entropy γ (f (L*y))
    (∀ n, Integrable (E n) (dx 1)) ∧
    Tendsto (fun n => ∫ y, |E n y| ∂dx 1) atTop (𝓝 0) := by
  intro E
  have hd : ContDiffOn ℝ 1 (entropy γ) {u | Physical γ u} :=
    (entropy_smooth hg).of_le (by decide)
  obtain ⟨M,hM⟩ := ((hd.locallyLipschitzOn (physical_convex hg)).mono
    hk).exists_lipschitzOnWith_of_compact (isCompact_closedBall p ρ)
  let W := fun (u : Profile) y => u (L*y)
  have hw {u : Profile} (h : RangeBound L p ρ u) : RangeBound 1 p ρ (W u) :=
    h.normalized hL
  have hb {u : Profile} (h : RangeBound L p ρ u) : ∀ᵐ y ∂dx 1, W u y ∈ closedBall p ρ := by
    exact (hw h).2
  have hi (n : ℕ) : Integrable (E n) (dx 1) :=
    (local_entropy_integrable hg hk (hw (hv n)).1 (hb (hv n))).sub
      (local_entropy_integrable hg hk (hw hf).1 (hb hf))
  refine ⟨hi,?_⟩
  have ht' : Tendsto (fun n => l1 1 (W (g n)) (W f)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => L⁻¹ * l1 L (g n) f) atTop (𝓝 0) := by
      simpa using ht.const_mul L⁻¹
    apply hh.congr
    intro n
    have hx (x : ℝ) : x/L⁻¹ = L*x := by rw [div_inv_eq_mul,mul_comm]
    simpa only [inv_mul_cancel₀ hL.ne',hx,W] using (scale_l1 (L := L) (inv_pos.mpr hL) (g n) f).symm
  refine squeeze_zero (fun n => integral_nonneg (fun y => abs_nonneg _)) ?_
    (show Tendsto (fun n => (M:ℝ)*l1 1 (W (g n)) (W f)) atTop (𝓝 0) by
      simpa using ht'.const_mul (M:ℝ))
  intro n
  rw [l1, ← integral_const_mul]
  refine integral_mono_ae (hi n).abs ((((hw (hv n)).1.sub (hw hf).1).norm).const_mul _) ?_
  filter_upwards [hb (hv n),hb hf] with y hy hz
  exact hM.norm_sub_le hy hz



theorem graph_gain_limit {γ L ρ R T W : ℝ} {p : State} {f g : Profile}
    {u v : ℕ → Profile} {B : ℕ → ℝ}
    (hg : 1 < γ) (hL : 0 < L) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {a | Physical γ a})
    (hf : RangeBound L p ρ f) (hj : RangeBound L p ρ g)
    (hu : ∀ n, RangeBound L p ρ (u n)) (hv : ∀ n, RangeBound L p ρ (v n))
    (hs : Tendsto (fun n => l1 L (u n) f) atTop (𝓝 0))
    (ht : Tendsto (fun n => l1 L (v n) g) atTop (𝓝 0))
    (hb : ∀ n, 0 ≤ B n) (hB : Tendsto B atTop (𝓝 0))
    (h : ∀ n, RecordedGain γ L R T W (B n) (u n) (v n)) :
    EntropyApprox γ R T W (fun y => f (L*y)) (fun y => g (L*y)) := by
  unfold RecordedGain at h
  choose ι κ fi fk di dk A D P ha hd hjump hp hm he using h
  refine ⟨ι,κ,fi,fk,di,dk,A,D,P,B,ha,hd,hjump,hb,hB,hp,hm,?_⟩
  obtain ⟨hi,h₁⟩ := amplitude_entropy hg hL hr hk hj hv ht
  obtain ⟨hi',h₂⟩ := amplitude_entropy hg hL hr hk hf hu hs
  dsimp only
  refine entropy_difference (c := fun n => (P n).changeS)
    (d := fun y => entropy γ (g (L*y)) - entropy γ (f (L*y))) hi hi' h₁ h₂ ?_
  intro n
  filter_upwards [he n] with y hy
  rw [hy]
  ring



theorem graph_cubic {γ L ρ R T W : ℝ} {p : State} {f g : Profile}
    {u v : ℕ → Profile} {B : ℕ → ℝ}
    (hg : 1 < γ) (hL : 0 < L) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {a | Physical γ a})
    (hf : RangeBound L p ρ f) (hj : RangeBound L p ρ g)
    (hu : ∀ n, RangeBound L p ρ (u n)) (hv : ∀ n, RangeBound L p ρ (v n))
    (hs : Tendsto (fun n => l1 L (u n) f) atTop (𝓝 0))
    (ht : Tendsto (fun n => l1 L (v n) g) atTop (𝓝 0))
    (hb : ∀ n, 0 ≤ B n) (hB : Tendsto B atTop (𝓝 0))
    (h : ∀ n, RecordedGain γ L R T W (B n) (u n) (v n))
    (hR : R ≤ 1/2) (hW : 0 ≤ W) :
    ∃ d : ℝ → ℝ,
      (fun z => entropy γ (g (L*z)) - entropy γ (f (L*z))) =ᵐ[dx 1] d ∧
      (⨆ x ∈ Ioo (0:ℝ) 1, ENNReal.ofReal |d x|) + eVariationOn d (Ioo 0 1) ≤
        ENNReal.ofReal (16*shockCoeff γ * R^3) :=
  entropy_of_rows hg hR hW (graph_gain_limit hg hL hr hk hf hj hu hv hs ht hb hB h)

end Glass.Evolution12.Run.Graph
