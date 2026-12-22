import Paper.Sections.TrialPieces

/-! §8.1. At a batch boundary new frozen data may change the right hand
side. Join the states as functions of the parameter and retain the
prescribed derivative separately on every closed subinterval. -/
open Set MeasureTheory Filter
open scoped NNReal Topology

namespace Glass
variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E]
  {a m b : ℝ}

theorem join_steps {u v : P → ℝ → E} (ham : a ≤ m) (hmb : m ≤ b)
    (hu : ContinuousOn (fun z : P × ℝ => u z.1 z.2) (univ ×ˢ Icc a m))
    (hv : ContinuousOn (fun z : P × ℝ => v z.1 z.2) (univ ×ˢ Icc m b))
    (hl : ∀ p, ∃ L : ℝ≥0, LipschitzOnWith L (u p) (Icc a m))
    (hr : ∀ p, ∃ L : ℝ≥0, LipschitzOnWith L (v p) (Icc m b))
    (he : ∀ p, u p m = v p m) :
    ∃ w : P → ℝ → E,
      ContinuousOn (fun z : P × ℝ => w z.1 z.2) (univ ×ˢ Icc a b) ∧
      (∀ p, ∃ L : ℝ≥0, LipschitzOnWith L (w p) (Icc a b)) ∧
      (∀ p, EqOn (w p) (u p) (Icc a m)) ∧ ∀ p, EqOn (w p) (v p) (Icc m b) := by
  let w := fun (p : P) (t : ℝ) => u p (min t m) + v p (max t m) - v p m
  have lm : MapsTo (fun z : P × ℝ => (z.1,min z.2 m)) (univ ×ˢ Icc a b) (univ ×ˢ Icc a m) :=
    fun _ h => ⟨h.1,le_min h.2.1 ham,min_le_right _ _⟩
  have rm : MapsTo (fun z : P × ℝ => (z.1,max z.2 m)) (univ ×ˢ Icc a b) (univ ×ˢ Icc m b) :=
    fun _ h => ⟨h.1,le_max_right _ _,max_le h.2.2 hmb⟩
  have cm : MapsTo (fun z : P × ℝ => (z.1,m)) (univ ×ˢ Icc a b) (univ ×ˢ Icc m b) :=
    fun _ h => ⟨h.1,le_rfl,hmb⟩
  refine ⟨w,?_,?_,?_,?_⟩
  · have h₁ := hu.comp (continuous_fst.prodMk (continuous_snd.min continuous_const)).continuousOn lm
    have h₂ := hv.comp (continuous_fst.prodMk (continuous_snd.max continuous_const)).continuousOn rm
    have h₃ := hv.comp (continuous_fst.prodMk continuous_const).continuousOn cm
    exact (h₁.add h₂).sub h₃
  · intro p
    obtain ⟨L,hL⟩ := hl p
    obtain ⟨M,hM⟩ := hr p
    have h₁ : LipschitzOnWith (L * 1) (fun t => u p (min t m)) (Icc a b) :=
      hL.comp (LipschitzWith.id.min_const m).lipschitzOnWith
        (fun _ ht => ⟨le_min ht.1 ham,min_le_right _ _⟩)
    have h₂ : LipschitzOnWith (M * 1) (fun t => v p (max t m)) (Icc a b) :=
      hM.comp (LipschitzWith.id.max_const m).lipschitzOnWith
        (fun _ ht => ⟨le_max_right _ _,max_le ht.2 hmb⟩)
    exact ⟨_,(h₁.add h₂).sub (LipschitzWith.const (v p m)).lipschitzOnWith⟩
  · intro p t ht
    simp [w,min_eq_left ht.2,max_eq_right ht.2]
  · intro p t ht
    simp [w,min_eq_right ht.1,max_eq_left ht.1,he p]

theorem join_deriv_ae [NormedSpace ℝ E] {w u d : ℝ → E}
    (he : EqOn w u (Icc a b))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt u (d t) t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt w (d t) t := by
  rw [← restrict_Ioo_eq_restrict_Icc] at hd ⊢
  filter_upwards [hd,ae_restrict_mem measurableSet_Ioo] with t ht ht'
  apply ht.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht'.1 ht'.2] with s hs using he hs

end Glass
