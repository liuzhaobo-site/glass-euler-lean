import Paper.Sections.Compact

/-! §9. Additive errors in the time modulus vanish only along the sequence.
This generalizes the compact-cover argument of Compact.approx_uniform.
The approximants need not have a common time Lipschitz constant. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace Glass

variable {L T ρ C : ℝ} {p : State} {V : ℕ → Path} {U : Path}

theorem approx_uniform (hi : ∀ n, ∀ t ∈ Icc 0 T, Integrable (V n t) (dx L))
    (hf : ∀ t ∈ Icc 0 T, Integrable (U t) (dx L))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hc : ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      l1 L (V n t) (V n s) ≤ C * |t-s| + a n) (hu : LipBound L T C U)
    (ht : ∀ t ∈ Icc 0 T, Tendsto (fun n => l1 L (V n t) (U t)) along (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in along, ∀ t ∈ Icc 0 T, l1 L (V n t) (U t) < ε := by
  refine isCompact_Icc.induction_on (p := fun s => ∀ᶠ n in along, ∀ t ∈ s,
    l1 L (V n t) (U t) < ε) (by simp) ?_ ?_ ?_
  · intro s r h hr
    exact hr.mono fun n hn t h' => hn t (h h')
  · intro s r hs hr
    filter_upwards [hs,hr] with n hn hm t h
    exact h.elim (hn t) (hm t)
  · intro s hs
    have hct : Continuous (fun t : ℝ => C * |t-s|) := by fun_prop
    have hn := hct.continuousWithinAt (x := s) (s := Icc 0 T) |>.tendsto
    have hn' : ∀ᶠ t in 𝓝[Icc 0 T] s, C * |t-s| < ε/4 :=
      hn.eventually (gt_mem_nhds (by simp; linarith))
    refine ⟨{t | C * |t-s| < ε/4} ∩ Icc 0 T, inter_mem hn' self_mem_nhdsWithin, ?_⟩
    filter_upwards [(ht s hs).eventually (gt_mem_nhds (show 0 < ε/4 by linarith)),
      (ha.mono_left along_le).eventually (gt_mem_nhds (show 0 < ε/4 by linarith))]
      with n hn he' t h
    have h₁ := l1_tri (hi n t h.2) (hi n s hs) (hf t h.2)
    have h₂ := l1_tri (hi n s hs) (hf s hs) (hf t h.2)
    rw [l1_swap L (U s) (U t)] at h₂
    have h₃ : C * |t-s| < ε/4 := h.1
    change l1 L (V n s) (U s) < ε/4 at hn
    linarith [hc n s hs t h.2, hu s hs t h.2]

/-- Compactness in the uniform-in-time spatial L¹ metric. -/
theorem approx_compact (hL : 0 < L) (hr : 0 < ρ)
    (hb : ∀ n, ∀ t ∈ Icc 0 T, Near L p ρ (V n t)) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hc : ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      l1 L (V n t) (V n s) ≤ C * |t-s| + a n) :
    ∃ (U : Path) (k : ℕ → ℕ), StrictMono k ∧ Budget L T p ρ U ∧ LipBound L T C U ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, l1 L (V (k n) t) (U t) < ε := by
  have hex (t : ℝ) : ∃ f : Profile, t ∈ Icc 0 T → Near L p ρ f ∧
      Tendsto (fun n => l1 L (V n t) f) along (𝓝 0) := by
    by_cases h : t ∈ Icc 0 T
    · obtain ⟨f,hf⟩ := slice_compact hL hr (fun n => hb n t h)
      exact ⟨f,fun _ => hf⟩
    · exact ⟨const p,fun ht => (h ht).elim⟩
  choose U hu using hex
  have hi (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) := (hb n t ht).1
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) := (hu t ht).1.1
  have hl : LipBound L T C U := by
    intro s hs t ht
    have hlim : Tendsto (fun i => C * |t-s| + a i) along (𝓝 (C * |t-s|)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := C * |t-s|)).add (ha.mono_left along_le)
    exact le_of_tendsto_of_tendsto (l1_tendsto (fun i => hi i t ht) (fun i => hi i s hs)
      (hf t ht) (hf s hs) (hu t ht).2 (hu s hs).2) hlim (Eventually.of_forall fun i => hc i s hs t ht)
  have he (n : ℕ) := ((eventually_ge_atTop n |>.filter_mono along_le).and
    (approx_uniform hi hf ha hc hl (fun t ht => (hu t ht).2)
      (show 0 < 1 / ((n : ℝ)+1) by positivity))).exists
  choose m hm hm' using he
  obtain ⟨j,hj,hj'⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_atTop_mono hm tendsto_id)
  refine ⟨U, m ∘ j,hj',⟨lip_continuous hf hl,fun t ht => (hu t ht).1⟩,hl,?_⟩
  intro ε he
  have ht : Tendsto (fun n => 1 / ((j n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hj.tendsto_atTop
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn t ht
  exact (hm' (j n) t ht).trans hn

end Glass
