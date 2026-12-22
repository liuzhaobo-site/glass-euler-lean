import Next.AnchoredEstimates
import Next.SlabCompact

open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass

/-- The common bounding radius and the time modulus are determined by
the total front strength, the speed bound and the compact coordinate set. -/
theorem anchored_compact {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L T A H S : ℝ} {p : State} {V : ℕ → Path} {δ B : ℕ → ℝ},
      0 < L → 0 < T → 0 < H → 0 ≤ S →
      closedBall p (2*(C*H)) ⊆ {u | Physical γ u} →
      Tendsto δ atTop (𝓝 0) → Tendsto B atTop (𝓝 0) → (∀ n, A+B n ≤ H) →
      (∀ n, AnchoredTrial γ L T (δ n) A (B n) S K p (V n)) →
      ∃ (U : Path) (k : ℕ → ℕ), StrictMono k ∧ Budget L T p (2*(C*H)) U ∧
        LipBound L T (C*H*S) U ∧ Admissible γ L T U ∧
        (∀ f : Profile, Integrable f (dx L) →
          Tendsto (fun n => l1 L (V n 0) f) atTop (𝓝 0) → SliceEq L (U 0) f) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, l1 L (V (k n) t) (U t) < ε := by
  obtain ⟨C,hC,hest⟩ := anchored_estimates hg hK
  refine ⟨C,hC,?_⟩
  intro L T A H S p V δ B hL hT hH hS hk hd hb hm hf
  have h (n : ℕ) := hest hT hS (hm n) (hf n)
  choose W hw he using fun n => time_measurable_rep hL (h n).1.1
  have hn (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : Near L p (2*(C*H)) (W n t) :=
    near_slice_eq ((h n).1.2 t ht) (EventuallyEq.symm (he n t ht))
  have hl (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      l1 L (W n t) (W n s) ≤ C*H*S * |t-s| + 0 := by
    rw [add_zero,l1_of_eq (he n t ht) (he n s hs)]
    exact (h n).2 s hs t ht
  obtain ⟨U,k,hk',hu,hl',ha,ht⟩ := slab_compact hg hL (by positivity) hk hn
    (a := fun _ => 0) tendsto_const_nhds hl hw hK hS hd hb
    (fun n => trial_congr (anchored_trial (hf n)) (he n))
  refine ⟨U,k,hk',hu,hl',ha,?_,?_⟩
  · intro f hi hinit
    have h₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
    have hz : Tendsto (fun _ : ℕ => l1 L f f) atTop (𝓝 0) := by simp [l1]
    have ht₀ : Tendsto (fun n => l1 L (V (k n) 0) (U 0)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [ht ε hε] with n hx
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _),
        ← l1_of_eq (g := U 0) (he (k n) 0 h₀) EventuallyEq.rfl]
      exact hx _ h₀
    apply l1_zero_eq (hu.1 _ h₀).1 hi
    exact tendsto_nhds_unique (l1_tendsto (F := fun n => V (k n) 0) (G := fun _ => f)
      (fun n => ((h (k n)).1.1 _ h₀).1) (fun _ => hi) (hu.1 _ h₀).1 hi ht₀ hz)
      (hinit.comp hk'.tendsto_atTop)
  intro ε hε
  filter_upwards [ht ε hε] with n hx t ht'
  rw [← l1_of_eq (g := U t) (he (k n) t ht') EventuallyEq.rfl]
  exact hx _ ht'

end Glass
