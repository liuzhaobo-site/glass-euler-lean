import Paper.Sections.Matched
import Paper.Sections.LimitSlice

open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass
variable {γ L T H ρ δ : ℝ} {p : State} {f : Profile}

def MatchStep (γ L T H ρ δ : ℝ) (p : State) (f : Profile) (F R : Path) : Prop :=
  Admissible γ L T F ∧ Budget L T p ρ F ∧ EntropyBudget γ L T p δ F ∧ SliceEq L (F 0) f ∧
    Budget L H p ρ R ∧ EntropyBudget γ L H p δ R ∧ SliceEq L (R 0) (const p) ∧
    ContactMatch γ L (F T) (R H)

private theorem on_physical {U : Path} (hu : Admissible γ L T U) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ∀ᵐ x ∂dx L, Physical γ (U t x) := by
  obtain ⟨_,_,hs,hv⟩ := hu.2.1
  exact (hv t ht).mono fun _ h => hs h

private theorem at_slice {V : ℕ → Path} {U : Path}
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, l1 L (V n t) (U t) < ε)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => l1 L (V n t) (U t)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hc ε he] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
  exact hn t ht

theorem matched_of_limit (hg : 1 < γ) (hL : 0 < L) (ht : 0 < T) (hh : 0 < H)
    (hr : 0 < ρ) (hc : PathCompact γ L p ρ)
    (F R : ℕ → Path) (hs : ∀ n, MatchStep γ L T H ρ δ p f (F n) (R n))
    (W : Path) (hw : Admissible γ L H (fun t => W (H-t))) (hW : TimeContinuous L H W)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 H, l1 L (R n t) (W t) < ε) :
    Matched γ L T H ρ δ p f := by
  have hF n := (hs n).2.1
  have hR n := (hs n).2.2.2.2.1
  obtain ⟨U,k,hk,hu,hb,ht'⟩ := hc T ht F (fun n => (hs n).1) hF
  have hv (t) (h : t ∈ Icc 0 H) : ∀ᵐ x ∂dx L, Physical γ (W t x) := by
    simpa only [sub_sub_cancel] using on_physical hw (t := H-t)
      ⟨sub_nonneg.mpr h.2,sub_le_self H h.1⟩
  have rv (t) (h : t ∈ Icc 0 H) :=
    slice_bounds_closed hg hL hr (hW t h).1 (hv t h) (fun n => (hR n).2 t h)
      (fun n => (hs n).2.2.2.2.2.1 t h) (at_slice hl h)
  have hrev : MapsTo (fun t => H-t) (Icc 0 H) (Icc 0 H) :=
    fun t h => ⟨sub_nonneg.mpr h.2,sub_le_self H h.1⟩
  have h₀ : (0:ℝ) ∈ Icc 0 H := left_mem_Icc.mpr hh.le
  have h₁ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr ht.le
  have h₂ : T ∈ Icc 0 T := right_mem_Icc.mpr ht.le
  have h₃ : H ∈ Icc 0 H := right_mem_Icc.mpr hh.le
  refine ⟨U,fun t => W (H-t),hu,hw,hb,⟨?_,fun t h => (rv _ (hrev h)).1⟩,
    ?_,fun t h => (rv _ (hrev h)).2,?_,?_,?_⟩
  · intro t h
    refine ⟨(hW _ (hrev h)).1,?_⟩
    have hc' : Continuous (fun t : ℝ => H-t) := continuous_const.sub continuous_id
    exact (hW _ (hrev h)).2.comp (hc'.continuousWithinAt.tendsto_nhdsWithin hrev)
  · intro t h
    exact (slice_bounds_closed hg hL hr (hb.1 t h).1 (on_physical hu h)
      (fun n => (hF (k n)).2 t h) (fun n => (hs (k n)).2.2.1 t h)
      (at_slice (V := F ∘ k) ht' h)).2
  · exact slice_eq_closed (hb.1 _ h₁).1 (fun n => ((hF (k n)).1 _ h₁).1)
      (at_slice (V := F ∘ k) ht' h₁) (fun n => (hs (k n)).2.2.2.1)
  · simp only [sub_zero]
    exact contact_closed (F := fun n => F (k n) T) (G := fun n => R (k n) H)
      hg hL (on_physical hu h₂) (hv H h₃)
      (fun n => ((hF (k n)).1 T h₂).1) (fun n => ((hR (k n)).1 H h₃).1)
      (hb.1 T h₂).1 (hW H h₃).1 (at_slice (V := F ∘ k) ht' h₂)
      ((at_slice hl h₃).comp hk.tendsto_atTop) (fun n => (hs (k n)).2.2.2.2.2.2.2)
  · simp only [sub_self]
    exact slice_eq_closed (hW _ h₀).1 (fun n => ((hR n).1 _ h₀).1)
      (at_slice hl h₀) (fun n => (hs n).2.2.2.2.2.2.1)

end Glass
