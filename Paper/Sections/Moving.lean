import Paper.Sections.Minimum
import Paper.Sections.Terminal
import Paper.Sections.Compact
import Paper.Sections.Restrict

open Set Filter MeasureTheory Metric
open scoped Topology
namespace Glass

def PathCompact (γ L : ℝ) (p : State) (ρ : ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ V : ℕ → Path, (∀ n, Admissible γ L T (V n)) →
    (∀ n, Budget L T p ρ (V n)) →
    ∃ (U : Path) (k : ℕ → ℕ), StrictMono k ∧ Admissible γ L T U ∧ Budget L T p ρ U ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, l1 L (V (k n) t) (U t) < ε

variable {γ L ρ R T : ℝ} {p : State} {U : Path} {V : ℕ → Path}

theorem moving_trace (hb : ∀ n, Budget L R p ρ (V n)) (hu : Budget L R p ρ U)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 R, l1 L (V n t) (U t) < ε)
    {r : ℕ → ℝ} (ht : T ∈ Icc 0 R) (hr : ∀ n, r n ∈ Icc 0 R)
    (h : Tendsto r atTop (𝓝 T)) :
    Tendsto (fun n => l1 L (V n (r n)) (U T)) atTop (𝓝 0) := by
  have ha : Tendsto (fun n => l1 L (V n (r n)) (U (r n))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hc ε he] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (l1_nonneg _ _ _)]
    exact hn (r n) (hr n)
  have hz := (hu.1 T ht).2.comp (tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall hr⟩)
  exact squeeze_zero (fun _ => l1_nonneg _ _ _)
    (fun n => l1_tri ((hb n).2 _ (hr n)).1 (hu.2 _ (hr n)).1 (hu.2 T ht).1)
    (by simpa only [add_zero, Function.comp_apply] using ha.add hz)

theorem closed_of_compact (hg : 1 < γ) (hL : 0 < L) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hc : PathCompact γ L p ρ) :
    ReachClosed γ L p ρ := by
  intro f A ha T hT h
  let R := T + 1
  let r (n : ℕ) := T + 1 / ((n : ℝ)+1)
  have hr' (n : ℕ) : r n ∈ Icc 0 R :=
    ⟨by unfold r; positivity,add_le_add le_rfl (div_le_self zero_le_one (by simp))⟩
  have hR : 0 < R := by unfold R; positivity
  choose q hq hw using h
  choose V hv hb hi he using fun n => reach_extend hg hL (hw n) (hr' n).2
  obtain ⟨U,k,hm,hu,bu,hc'⟩ := hc R hR V hv hb
  have h₀ := left_mem_Icc.mpr hR.le
  have h₁ : T ∈ Icc 0 R := ⟨hT.le,le_add_of_nonneg_right zero_le_one⟩
  have hz := moving_trace (V := V ∘ k) (fun n => hb (k n)) bu hc' (r := fun _ => 0)
    h₀ (fun _ => h₀) tendsto_const_nhds
  have hi' : SliceEq L (U 0) f := by
    have ht : Tendsto (fun _ : ℕ => l1 L f (U 0)) atTop (𝓝 0) :=
      hz.congr' (Eventually.of_forall fun n => l1_of_eq (hi (k n)) EventuallyEq.rfl)
    rw [l1_swap] at ht
    exact l1_zero_eq (bu.2 0 h₀).1 (((hb 0).2 0 h₀).1.congr (hi 0))
      (tendsto_nhds_unique tendsto_const_nhds ht)
  have hrt : Tendsto r atTop (𝓝 T) := by
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add T
  have ht := moving_trace (V := V ∘ k) (fun n => hb (k n)) bu hc' h₁
    (fun n => hr' (k n)) (hrt.comp hm.tendsto_atTop)
  obtain ⟨v,hv',hev⟩ := terminal_closed hL hr ha
    (F := fun n => V (k n) (r (k n))) (fun n => (hb (k n)).2 _ (hr' (k n)))
    (bu.2 T h₁) ht (fun n => ⟨q (k n),hq (k n),he (k n) _ ⟨le_rfl,(hr' (k n)).2⟩⟩)
  have hs : Icc 0 T ⊆ Icc 0 R := Icc_subset_Icc le_rfl h₁.2
  refine ⟨v,hv'.1,hT,hk hv'.2,U,admissible_restrict h₁.2 hu,⟨?_,fun t h => bu.2 t (hs h)⟩,hi',hev⟩
  intro t h
  exact ⟨(bu.1 t (hs h)).1, (bu.1 t (hs h)).2.mono_left (nhdsWithin_mono _ hs)⟩

end Glass
