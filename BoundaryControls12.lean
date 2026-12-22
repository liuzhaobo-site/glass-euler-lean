import BoundaryValue12
import Paper.Sections.MeanTime
import Paper.Sections.SliceLimit
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Realize the interior boundary traces by Borel functions of time.
This uses continuity of spatial averages, with no assumption about the
time variation of the controls. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace Glass.Boundary12
variable {L T a : ℝ} {U : Path} {f : Profile} {u : State}

def width (L : ℝ) (n : ℕ) : ℝ := min (L/3) (1/((n:ℝ)+1))

theorem width_small (hL : 0 < L) (n : ℕ) : 0 < width L n ∧ 2 * width L n < L := by
  unfold width
  exact ⟨by positivity,by linarith [min_le_left (L/3) (1/((n:ℝ)+1))]⟩

theorem Interior.recover (hL : 0 < L) (ha : a = 0 ∨ a = L) (hi : Integrable f (dx L))
    (h : Interior L a f u) :
    Tendsto (fun n => rightMean (width L n) f (slot L a (width L n))) atTop (𝓝 u) := by
  have ht : Tendsto (width L) atTop (𝓝 0) := by
    unfold width
    simpa only [min_eq_right (by positivity : (0:ℝ) ≤ L/3)] using
      (tendsto_const_nhds (x := L/3)).min (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨r,hr,hb⟩ := h.mean ha hi (ε/2) (half_pos he)
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hr))] with n hn
  rw [dist_eq_norm]
  obtain ⟨hh,hl⟩ := width_small hL n
  have hn' : width L n < r/2 := hn
  exact (hb _ hh hl (by linarith)).trans_lt (half_lt_self he)

theorem Interior.unique (hL : 0 < L) (ha : a = 0 ∨ a = L) (hi : Integrable f (dx L))
    (h : Interior L a f u) {v : State} (h' : Interior L a f v) : u = v :=
  tendsto_nhds_unique (h.recover hL ha hi) (h'.recover hL ha hi)

def Controls (L T : ℝ) (K : Set State) (U : Path) : Prop :=
  ∃ b₀ b₁ : Icc (0:ℝ) T → State, Measurable b₀ ∧ Measurable b₁ ∧
    ∀ t, b₀ t ∈ K ∧ b₁ t ∈ K ∧
      Interior L 0 (U t.val) (b₀ t) ∧ Interior L L (U t.val) (b₁ t)

theorem control (hL : 0 < L) (ha : a = 0 ∨ a = L) (hc : TimeContinuous L T U)
    (ht : ∀ t ∈ Icc 0 T, tv L (U t) < ∞) :
    ∃ b : Icc (0:ℝ) T → State, Measurable b ∧ ∀ t, Interior L a (U t.val) (b t) := by
  choose b hb using (fun t : Icc (0:ℝ) T => interior_exists hL ha (ht _ t.property))
  refine ⟨b,?_,hb⟩
  let F (n : ℕ) (t : Icc (0:ℝ) T) := rightMean (width L n) (U t.val) (slot L a (width L n))
  refine measurable_of_tendsto_metrizable (f := F) (fun n => ?_) ?_
  · obtain ⟨hh,hl⟩ := width_small hL n
    exact (continuousOn_iff_continuous_domRestrict.mp
      (rightMean_time_continuous hh (slot_inside ha hh hl).1 hc)).measurable
  · exact tendsto_pi_nhds.mpr fun t => (hb t).recover hL ha (hc _ t.property).1

theorem controls (hL : 0 < L) (hc : TimeContinuous L T U)
    (ht : ∀ t ∈ Icc 0 T, tv L (U t) < ∞)
    {K : Set State} (hk : IsClosed K) (hv : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, U t x ∈ K) :
    Controls L T K U := by
  obtain ⟨b₀,h₀,hb₀⟩ := control hL (Or.inl rfl) hc ht
  obtain ⟨b₁,h₁,hb₁⟩ := control hL (Or.inr rfl) hc ht
  exact ⟨b₀,b₁,h₀,h₁,fun t =>
    ⟨(hb₀ t).mem hL (Or.inl rfl) hk (hv _ t.property),
      (hb₁ t).mem hL (Or.inr rfl) hk (hv _ t.property),hb₀ t,hb₁ t⟩⟩

theorem strong_trace (hc : TimeContinuous L T U) {s : ℝ} (hs : s ∈ Icc 0 T)
    (heq : SliceEq L (U s) f) :
    Tendsto (fun t => l1 L (U t) f) (𝓝[Icc 0 T] s) (𝓝 0) := by
  have he (t : ℝ) : l1 L (U t) (U s) = l1 L (U t) f :=
    l1_of_eq EventuallyEq.rfl heq
  simp_rw [← he]
  exact (hc s hs).2

end Glass.Boundary12
