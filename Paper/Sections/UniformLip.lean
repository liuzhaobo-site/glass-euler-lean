import Paper.Sections.TimeLip
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! A single smallness radius for all centres in a compact physical set. -/
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
namespace Glass

/-- Moving the centre costs at most its displacement in the essential
supremum and does not change the variation of the profile. -/
theorem near_recenter {L ρ : ℝ} {p : State} {f : Profile} (hρ : 0 ≤ ρ)
    (hf : Near L p ρ f) (q : State) : Near L q (ρ + ‖p-q‖) f := by
  have hc : eLpNorm (fun _ : ℝ => p-q) ∞ (dx L) ≤ ENNReal.ofReal ‖p-q‖ := by
    rw [eLpNorm_exponent_top aestronglyMeasurable_const]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun _ => le_rfl)
  have he : (fun x => f x - q) = (fun x => f x - p) + (fun _ => p-q) := by
    funext x
    exact (sub_add_sub_cancel _ _ _).symm
  refine ⟨hf.1,?_⟩
  rw [he, ENNReal.ofReal_add hρ (norm_nonneg _)]
  apply (add_le_add_left (eLpNorm_add_le (by simp)) _).trans
  rw [add_right_comm]
  exact add_le_add hf.2 hc

theorem uniform_timeLip {γ : ℝ} (hg : 1 < γ) {K : Set State} (hK : IsCompact K)
    (hk : K ⊆ {u | Physical γ u}) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ K, ∀ L T ρ : ℝ, 0 < L → 0 < T → 0 < ρ → ρ ≤ r →
      ∀ U, Admissible γ L T U → Budget L T p ρ U → TimeLip L T U := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,fun _ h => False.elim h⟩
  · rintro s t hst ⟨r,hr,h⟩
    exact ⟨r,hr,fun p hp => h p (hst hp)⟩
  · rintro s t ⟨a,ha,h⟩ ⟨b,hb,h'⟩
    refine ⟨min a b,lt_min ha hb,?_⟩
    intro p hp L T ρ hL hT hρ hρr
    rcases hp with hs | ht
    · exact h p hs L T ρ hL hT hρ (le_min_iff.mp hρr).1
    · exact h' p ht L T ρ hL hT hρ (le_min_iff.mp hρr).2
  intro q hq
  obtain ⟨r,C,hr,hC,est⟩ := time_lip hg (hk hq)
  have hr' : 0 < r/2 := by positivity
  refine ⟨ball q (r/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr'),r/2,hr',?_⟩
  intro p hp L T ρ hL hT hρ hρr U hu hb
  rw [mem_ball,dist_eq_norm] at hp
  have hb' : Budget L T q (ρ + ‖p-q‖) U :=
    ⟨hb.1,fun t ht => near_recenter hρ.le (hb.2 t ht) q⟩
  exact ⟨fun t ht => (hb.2 t ht).1, C * (ρ + ‖p-q‖),by positivity,
    est L T _ hL hT (by positivity) (by linarith) U hu hb'⟩

end Glass
