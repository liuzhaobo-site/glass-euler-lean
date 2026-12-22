import Limit12
open MeasureTheory Set Filter Metric
open scoped Topology
namespace Glass.New12

variable {γ T H ρ δ : ℝ} {f : Profile} {F R : ℕ → Path}

/-- Only the proxy traces need exact matching. The actual terminal
traces may carry separate vanishing L¹ errors. -/
def NearPair (γ T H ρ δ : ℝ) (p : State) (F R : Path) (A B : Profile) : Prop :=
  Budget 1 T p ρ F ∧ EntropyBudget γ 1 T p δ F ∧
  (∀ t ∈ Icc 0 H, Near 1 p ρ (R t)) ∧ EntropyBudget γ 1 H p δ R ∧
  SliceEq 1 (R 0) (const p) ∧ Integrable A (dx 1) ∧ Integrable B (dx 1) ∧ ContactMatch γ 1 A B

variable {A B : ℕ → Profile}

theorem near_match_limit (hg : 1 < γ) (ht : 0 < T) (hh : 0 < H) (hr : 0 < ρ)
    (hc : closedBall (reference γ) ρ ⊆ {u | Physical γ u}) (hi : Integrable f (dx 1))
    (hf : ForwardApprox γ T f F)
    (hp : ∀ n, NearPair γ T H ρ δ (reference γ) (F n) (R n) (A n) (B n))
    (ha₀ : Tendsto (fun n => l1 1 (A n) (F n T)) atTop (𝓝 0))
    (hb₀ : Tendsto (fun n => l1 1 (B n) (R n H)) atTop (𝓝 0))
    (W : Path) (hw : Admissible γ 1 H (fun t => W (H-t))) (hW : TimeContinuous 1 H W)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 H, l1 1 (R n t) (W t) < ε) :
    Matched γ 1 T H ρ δ (reference γ) f := by
  obtain ⟨hinit,hm,⟨C,a,ha,hmod⟩,hweak,hent⟩ := hf
  obtain ⟨U,k,hk,bu,hu,hlim⟩ :=
    forward_limit hg ht hr hc (V := F) (fun n => (hp n).1) ha hmod hm hweak hent
  have hF {t : ℝ} (h : t ∈ Icc 0 T) :
      Tendsto (fun n => l1 1 (F (k n) t) (U t)) atTop (𝓝 0) :=
    moving_trace (V := F ∘ k) (fun n => (hp (k n)).1) bu hlim
      (r := fun _ => t) h (fun _ => h) tendsto_const_nhds
  have hR {t : ℝ} (h : t ∈ Icc 0 H) :
      Tendsto (fun n => l1 1 (R n t) (W t)) atTop (𝓝 0) :=
    tendsto_order.mpr ⟨fun _ he => Eventually.of_forall fun _ =>
      he.trans_le (l1_nonneg _ _ _), fun ε he => (hl ε he).mono fun _ hz => hz t h⟩
  have rev : MapsTo (fun t => H-t) (Icc 0 H) (Icc 0 H) :=
    fun _ h => ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have physU {t : ℝ} (h : t ∈ Icc 0 T) : ∀ᵐ x ∂dx 1, Physical γ (U t x) :=
    (near_ae hr.le (bu.2 t h)).mono fun _ hx => hc (mem_closedBall.mpr
      (by rwa [dist_eq_norm]))
  have physW {t : ℝ} (h : t ∈ Icc 0 H) : ∀ᵐ x ∂dx 1, Physical γ (W t x) := by
    obtain ⟨K,_,hs,hK⟩ := hw.2.1
    have hv := hK (H-t) (rev h)
    simp only [sub_sub_cancel] at hv
    exact hv.mono fun _ hx => hs hx
  have bw {t : ℝ} (h : t ∈ Icc 0 H) :=
    slice_bounds_closed hg one_pos hr (hW t h).1 (physW h)
      (fun n => (hp n).2.2.1 t h) (fun n => (hp n).2.2.2.1 t h) (hR h)
  have ht₀ := left_mem_Icc.mpr ht.le
  have ht₁ := right_mem_Icc.mpr ht.le
  have hh₀ := left_mem_Icc.mpr hh.le
  have hh₁ := right_mem_Icc.mpr hh.le
  refine ⟨U,fun t => W (H-t),hu,hw,bu,⟨?_,fun _ h => (bw (rev h)).1⟩,
    ?_,fun _ h => (bw (rev h)).2,?_,?_,?_⟩
  · intro t h
    have hm' : Continuous (fun s : ℝ => H-s) := continuous_const.sub continuous_id
    exact ⟨(hW _ (rev h)).1,(hW _ (rev h)).2.comp
      (hm'.continuousWithinAt.tendsto_nhdsWithin rev)⟩
  · intro t h
    exact (slice_bounds_closed hg one_pos hr (bu.1 t h).1 (physU h)
      (fun n => (hp (k n)).1.2 t h) (fun n => (hp (k n)).2.1 t h) (hF h)).2
  · apply l1_zero_eq (bu.1 _ ht₀).1 hi
    have hz : Tendsto (fun _ : ℕ => l1 1 f f) atTop (𝓝 0) := by simp [l1]
    exact tendsto_nhds_unique (l1_tendsto (F := fun n => F (k n) 0) (G := fun _ => f)
      (fun n => ((hp (k n)).1.1 _ ht₀).1) (fun _ => hi) (bu.1 _ ht₀).1 hi (hF ht₀) hz)
      (hinit.comp hk.tendsto_atTop)
  · simp only [sub_zero]
    have hA := fun n => (hp (k n)).2.2.2.2.2.1
    have hB := fun n => (hp (k n)).2.2.2.2.2.2.1
    refine contact_closed (F := A ∘ k) (G := B ∘ k) hg one_pos (physU ht₁) (physW hh₁)
      hA hB (bu.1 T ht₁).1 (hW H hh₁).1 ?_ ?_ (fun n => (hp (k n)).2.2.2.2.2.2.2)
    · exact squeeze_zero (fun _ => l1_nonneg _ _ _) (fun n =>
        l1_tri (hA n) (((hp (k n)).1.1 T ht₁).1) (bu.1 T ht₁).1)
        (by simpa only [zero_add,Function.comp_def] using
          (ha₀.comp hk.tendsto_atTop).add (hF ht₁))
    · exact squeeze_zero (fun _ => l1_nonneg _ _ _) (fun n =>
        l1_tri (hB n) (((hp (k n)).2.2.1 H hh₁).1) (hW H hh₁).1)
        (by simpa only [zero_add,Function.comp_def] using
          (hb₀.add (hR hh₁)).comp hk.tendsto_atTop)
  · simp only [sub_self]
    exact slice_eq_closed (hW _ hh₀).1 (fun n => ((hp n).2.2.1 _ hh₀).1)
      (hR hh₀) (fun n => (hp n).2.2.2.2.1)

theorem near_match_from_reverse {C d K : ℝ} (hg : 1 < γ) (ht : 0 < T) (hh : 0 < H) (hr : 0 < ρ)
    (hc : closedBall (reference γ) ρ ⊆ {u | Physical γ u}) (hi : Integrable f (dx 1))
    (hf : ForwardApprox γ T f F)
    (hp : ∀ n, NearPair γ T H ρ δ (reference γ) (F n) (R n) (A n) (B n))
    (ha : Tendsto (fun n => l1 1 (A n) (F n T)) atTop (𝓝 0))
    (hb : Tendsto (fun n => l1 1 (B n) (R n H)) atTop (𝓝 0))
    (h : ReverseConclusion γ H C d K (reference γ) R) :
    Matched γ 1 T H ρ δ (reference γ) f := by
  obtain ⟨W,σ,hσ,hW,_,_,_,_,had,_,hconv⟩ := h
  exact near_match_limit (A := A ∘ σ) (B := B ∘ σ) (R := R ∘ σ)
    hg ht hh hr hc hi (hf.subseq hσ) (fun n => hp (σ n))
    (ha.comp hσ.tendsto_atTop) (hb.comp hσ.tendsto_atTop) W had hW.1 hconv

end Glass.New12
