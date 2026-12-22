import Paper.Sections.TrialPicard

/-! A frozen parameter need only enter the evolution continuously.
Control the field perturbation on the single reference trajectory. -/

open Set Metric Filter
open scoped NNReal Topology

namespace Glass

variable {E P : Type*} [NormedAddCommGroup E] [TopologicalSpace P]
  {a b : ℝ} {f : P → ℝ → E → E} {K : ℝ≥0}

private theorem picard_uniform_field
    (hl : ∀ p t, t ∈ Icc a b → LipschitzWith K (f p t))
    (hc : ∀ x, ContinuousOn (fun z : P × ℝ => f z.1 z.2 x) (univ ×ˢ Icc a b))
    {u : ℝ → E} (hu : ContinuousOn u (Icc a b)) (p : P) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc a b, dist (f p t (u t)) (f q t (u t)) ≤ δ := by
  have h₁ : ContinuousOn (fun z : E × P × ℝ => f z.2.1 z.2.2 z.1)
      (univ ×ˢ (univ ×ˢ Icc a b)) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith _ K (fun x _ => hc x)
      (fun z hz => (hl z.1 z.2 hz.2).lipschitzOnWith)
  have h₂ : ContinuousOn (fun z : P × ℝ => f z.1 z.2 (u z.2)) (univ ×ˢ Icc a b) :=
    h₁.comp ((hu.comp continuous_snd.continuousOn (fun _ hz => hz.2)).prodMk
      continuousOn_id) (fun _ hz => ⟨mem_univ _,hz⟩)
  have h₃ : ContinuousOn (fun z : P × ℝ => f p z.2 (u z.2)) (univ ×ˢ Icc a b) :=
    h₂.comp (continuousOn_const.prodMk continuous_snd.continuousOn)
      (fun _ hz => ⟨mem_univ _,hz.2⟩)
  have h₄ : ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc a b, t ∈ Icc a b →
      dist (f p t (u t)) (f q t (u t)) ≤ δ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have h := (h₃ (p,t) ⟨mem_univ _,ht⟩).tendsto.dist (h₂ (p,t) ⟨mem_univ _,ht⟩).tendsto
    have h' := h.eventually (gt_mem_nhds (show dist (f p t (u t)) (f p t (u t)) < δ by
      simpa using hδ))
    filter_upwards [eventually_nhdsWithin_iff.mp h'] with z hz hzt
    exact le_of_lt (hz ⟨mem_univ _,hzt⟩)
  exact h₄.mono fun q h t ht => h t ht ht

private theorem picard_small_error {ε : ℝ} (hε : 0 < ε) (K T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ gronwallBound δ K δ T < ε := by
  have h : Continuous (fun δ => gronwallBound δ K δ T) := by
    by_cases hK : K = 0
    · simp only [hK,gronwallBound_K0]
      fun_prop
    · simp only [gronwallBound_of_K_ne_0 hK]
      fun_prop
  have h' : ∀ᶠ δ in 𝓝[>] (0:ℝ), gronwallBound δ K δ T < ε :=
    h.continuousWithinAt.eventually (gt_mem_nhds (by simpa only [gronwallBound_ε0_δ0] using hε))
  exact ((eventually_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioi 0).and h').exists

variable [NormedSpace ℝ E]

private theorem picard_parameters_continuous
    (hl : ∀ p t, t ∈ Icc a b → LipschitzWith K (f p t))
    (hc : ∀ x, ContinuousOn (fun z : P × ℝ => f z.1 z.2 x) (univ ×ˢ Icc a b))
    {Φ : P → E → ℝ → E} (hx : ∀ p x, Φ p x a = x)
    (hd : ∀ p x t, t ∈ Icc a b → HasDerivWithinAt (Φ p x) (f p t (Φ p x t)) (Icc a b) t) :
    ContinuousOn (fun z : (P × E) × ℝ => Φ z.1.1 z.1.2 z.2) (univ ×ˢ Icc a b) := by
  have ht (p : P) (x : E) := HasDerivWithinAt.continuousOn (hd p x)
  have right (p : P) (x : E) (t) (ht : t ∈ Ico a b) :
      HasDerivWithinAt (Φ p x) (f p t (Φ p x t)) (Ici t) t :=
    (hd p x t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  rintro ⟨⟨p,x⟩,t⟩ ⟨_,hmem⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hbound⟩ := picard_small_error (half_pos hε) K (b-a)
  let l := 𝓝[univ ×ˢ Icc a b] ((p,x),t)
  have hp : Tendsto (fun z : (P × E) × ℝ => z.1.1) l (𝓝 p) :=
    (continuous_fst.comp continuous_fst).continuousWithinAt
  have hy : Tendsto (fun z : (P × E) × ℝ => z.1.2) l (𝓝 x) :=
    (continuous_snd.comp continuous_fst).continuousWithinAt
  have hs : Tendsto (fun z : (P × E) × ℝ => z.2) l (𝓝[Icc a b] t) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ hz => hz.2)
  have hc' : Tendsto (fun z : (P × E) × ℝ => Φ p x z.2) l (𝓝 (Φ p x t)) :=
    (ht p x t hmem).tendsto.comp hs
  filter_upwards [hp.eventually (picard_uniform_field hl hc (ht p x) p hδ),
    Metric.tendsto_nhds.mp hy δ hδ, hs.eventually eventually_mem_nhdsWithin,
    Metric.tendsto_nhds.mp hc' (ε/2) (half_pos hε)] with z hq hz hs' htime
  let q := z.1.1
  let y := z.1.2
  have hcmp := dist_le_of_approx_trajectories_ODE_of_mem (s := fun _ => univ)
    (v := f q) (K := K) (εf := 0) (εg := δ) (δ := δ)
    (fun r hr => (hl q r (Ico_subset_Icc_self hr)).lipschitzOnWith)
    (ht q y) (right q y) (fun _ _ => le_of_eq (dist_self _)) (fun _ _ => trivial)
    (ht p x) (right p x) (fun r hr => hq r (Ico_subset_Icc_self hr)) (fun _ _ => trivial)
    (by rw [hx,hx]; exact le_of_lt hz) z.2 hs'
  rw [zero_add] at hcmp
  have he := hcmp.trans_lt (((gronwallBound_mono hδ.le hδ.le K.property)
    (sub_le_sub hs'.2 (le_refl a))).trans_lt hbound)
  exact (dist_triangle _ (Φ p x z.2) _).trans_lt
    ((add_lt_add he htime).trans_eq (add_halves ε))

/-- Continuous dependence on an arbitrary frozen parameter, the initial state
and time, with the Lipschitz estimate required only in the evolving state. -/
theorem trial_parameters [CompleteSpace E] (hab : a ≤ b)
    (hl : ∀ p t, t ∈ Icc a b → LipschitzWith K (f p t))
    (hc : ∀ x, ContinuousOn (fun z : P × ℝ => f z.1 z.2 x) (univ ×ˢ Icc a b)) :
    ∃ Φ : P → E → ℝ → E, (∀ p x, Φ p x a = x) ∧
      (∀ p x t, t ∈ Icc a b → HasDerivWithinAt (Φ p x) (f p t (Φ p x t)) (Icc a b) t) ∧
      ContinuousOn (fun z : (P × E) × ℝ => Φ z.1.1 z.1.2 z.2) (univ ×ˢ Icc a b) ∧
      (∀ p t, t ∈ Icc a b →
        LipschitzWith (Real.exp ((K:ℝ)*(t-a))).toNNReal (fun x => Φ p x t)) ∧
      ∀ p x (u : ℝ → E), u a = x →
        (∀ t ∈ Icc a b, HasDerivWithinAt u (f p t (u t)) (Icc a b) t) →
        EqOn u (Φ p x) (Icc a b) := by
  have h (p : P) (x : E) : ContinuousOn (fun t => f p t x) (Icc a b) :=
    (hc x).comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨mem_univ _,ht⟩)
  choose Φ hx hd _ hL hu using fun p => trial_picard hab (hl p) (h p)
  exact ⟨Φ,hx,hd,picard_parameters_continuous hl hc hx hd,hL,hu⟩

end Glass
