import Paper.Sections.SliceLimit
import Paper.Sections.BVLimit
import Paper.Sections.NearRep

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace Glass

variable {L T ρ C : ℝ} {p : State} {V : ℕ → Path} {U : Path}

theorem slice_compact {F : ℕ → Profile} (hL : 0 < L) (hr : 0 < ρ)
    (hF : ∀ n, Near L p ρ (F n)) :
    ∃ f, Near L p ρ f ∧ Tendsto (fun n => l1 L (F n) f) along (𝓝 0) := by
  let ε (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have hε : Tendsto ε along (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left along_le
  choose G he a ha hb hc hv using fun i => near_rep hr (show 0 < ε i by unfold ε; positivity) (hF i)
  obtain ⟨A,hA,hta⟩ := along_limit (isCompact_Icc (a := 0) (b := ρ)) a
    (fun i => ⟨ha i,hb i⟩)
  choose f _ ht using fun x => along_limit (isCompact_closedBall p ρ) (fun i => G i x)
    (fun i => mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hc i x).trans (hb i)))
  have hf (x : ℝ) : ‖f x - p‖ ≤ A :=
    le_of_tendsto_of_tendsto ((ht x).sub tendsto_const_nhds).norm hta
      (Eventually.of_forall fun i => hc i x)
  have ht' : eVariationOn f (Ioo 0 L) ≤ ENNReal.ofReal (ρ-A) :=
    variation_limit (fun x _ => ht x)
      (show Tendsto (fun i => ρ-a i + ε i) along (𝓝 (ρ-A)) by
        simpa only [add_zero] using ((tendsto_const_nhds (x := ρ)).sub hta).add hε) hv
  have hi (i : ℕ) : eVariationOn (G i) (Ioo 0 L) ≤ ENNReal.ofReal (ρ+1) := by
    refine (hv i).trans (ENNReal.ofReal_le_ofReal (add_le_add (sub_le_self _ (ha i)) ?_))
    unfold ε
    exact div_le_self zero_le_one (by simp)
  have hh := bv_tendsto_l1 (l := along) hL hi
    (ht'.trans (ENNReal.ofReal_le_ofReal (by linarith [hA.1]))) (fun x _ => ht x)
  exact ⟨f,near_limit hA hf ht',hh.congr' (Eventually.of_forall fun i =>
    (l1_of_eq (g := f) (he i) EventuallyEq.rfl).symm)⟩

def LipBound (L T C : ℝ) (U : Path) : Prop :=
  ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, l1 L (U t) (U s) ≤ C * |t-s|

theorem lip_continuous (hf : ∀ t ∈ Icc 0 T, Integrable (U t) (dx L))
    (hc : LipBound L T C U) : TimeContinuous L T U := by
  intro s hs
  refine ⟨hf s hs,squeeze_zero' (Eventually.of_forall fun _ => l1_nonneg _ _ _)
    (g := fun t => C * |t-s|) ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht using hc s hs t ht
  · have ht : Continuous (fun t => C * |t-s|) := by fun_prop
    simpa using ht.continuousWithinAt (x := s) (s := Icc 0 T) |>.tendsto

theorem lip_uniform (hi : ∀ n, ∀ t ∈ Icc 0 T, Integrable (V n t) (dx L))
    (hf : ∀ t ∈ Icc 0 T, Integrable (U t) (dx L))
    (hc : ∀ n, LipBound L T C (V n)) (hu : LipBound L T C U)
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
    have hn' : ∀ᶠ t in 𝓝[Icc 0 T] s, C * |t-s| < ε/3 :=
      hn.eventually (gt_mem_nhds (by simp; linarith))
    refine ⟨{t | C * |t-s| < ε/3} ∩ Icc 0 T, inter_mem hn' self_mem_nhdsWithin, ?_⟩
    filter_upwards [(ht s hs).eventually (gt_mem_nhds (show 0 < ε/3 by linarith))]
      with n hn t h
    have h₁ := l1_tri (hi n t h.2) (hi n s hs) (hf t h.2)
    have h₂ := l1_tri (hi n s hs) (hf s hs) (hf t h.2)
    rw [l1_swap L (U s) (U t)] at h₂
    have h₃ : C * |t-s| < ε/3 := h.1
    change l1 L (V n s) (U s) < ε/3 at hn
    linarith [hc n s hs t h.2, hu s hs t h.2]

/-- Compactness in the uniform-in-time spatial L¹ metric. -/
theorem budget_compact (hL : 0 < L) (hr : 0 < ρ)
    (hb : ∀ n, Budget L T p ρ (V n)) (hc : ∀ n, LipBound L T C (V n)) :
    ∃ (U : Path) (k : ℕ → ℕ), StrictMono k ∧ Budget L T p ρ U ∧ LipBound L T C U ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, l1 L (V (k n) t) (U t) < ε := by
  have hex (t : ℝ) : ∃ f : Profile, t ∈ Icc 0 T → Near L p ρ f ∧
      Tendsto (fun n => l1 L (V n t) f) along (𝓝 0) := by
    by_cases h : t ∈ Icc 0 T
    · obtain ⟨f,hf⟩ := slice_compact hL hr (fun n => (hb n).2 t h)
      exact ⟨f,fun _ => hf⟩
    · exact ⟨const p,fun ht => (h ht).elim⟩
  choose U hu using hex
  have hi (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) := ((hb n).2 t ht).1
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) := (hu t ht).1.1
  have hl : LipBound L T C U := by
    intro s hs t ht
    exact le_of_tendsto (l1_tendsto (fun i => hi i t ht) (fun i => hi i s hs)
      (hf t ht) (hf s hs) (hu t ht).2 (hu s hs).2) (Eventually.of_forall fun i => hc i s hs t ht)
  have he (n : ℕ) := ((eventually_ge_atTop n |>.filter_mono along_le).and
    (lip_uniform hi hf hc hl (fun t ht => (hu t ht).2)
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
