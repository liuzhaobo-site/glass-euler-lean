import Next.RecordedGain
import Next.RecordedSlice

open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass

def RecordedTrial (γ L A V W B : ℝ) (p : State) (F : Path) : Prop :=
  ∃ b : ℝ → SlabData, (∀ t ∈ Icc (0:ℝ) 8, RecordedSlice γ L A V t p (F t) (b t)) ∧
    RecordedFlight L A V (b 4) ∧
    ∀ t ∈ Icc (0:ℝ) 8, RecordedGain γ L A 8 W B (F 0) (F t)

theorem recorded_tracking {γ L A V W ρ : ℝ} {p : State} {F : ℕ → Path} {U : Path}
    {B : ℕ → ℝ} (hg : 1 < γ) (hL : 0 < L) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {a | Physical γ a}) (hw : 0 ≤ W)
    (hb : ∀ n, 0 ≤ B n) (hB : Tendsto B atTop (𝓝 0))
    (hu : ∀ t ∈ Icc 0 8, Near L p ρ (U t))
    (hf : ∀ n, ∀ t ∈ Icc 0 8, Near L p ρ (F n t))
    (hc : ∀ t ∈ Icc 0 8, Tendsto (fun n => l1 L (F n t) (U t)) atTop (𝓝 0))
    (h : ∀ n, RecordedTrial γ L A V W (B n) p (F n)) :
    IntervalTracking γ L A V U p := by
  unfold RecordedTrial at h
  choose b hs hd he using h
  unfold RecordedFlight at hd
  choose fresh hp hsum hl hr' using hd
  refine ⟨W,fun t n => (b n t).m,fun t n => slabPos (b n t) t,fun t n => (b n t).f,
    fresh,?_,fun n => ⟨hp n,hsum n,hl n,hr' n⟩,?_,hw,?_⟩
  · intro t ht n
    have ha := hs n t ht
    exact ⟨ha.2.2.2.2.2.1,(recorded_sound hg hL ha).1,ha.2.2.2.2.2.2⟩
  · intro t ht
    obtain ⟨hi,hlim⟩ := window_convergence hg hL hr hk (hu t ht)
      (fun n => hf n t ht) (hc t ht)
    refine ⟨hi,hlim.congr (fun n => ?_)⟩
    apply integral_congr_ae
    filter_upwards [(recorded_sound hg hL (hs n t ht)).2] with y hy
    rw [hy]
    rfl
  intro t ht
  have hz : (0:ℝ) ∈ Icc 0 8 := by simp
  exact recorded_gain_limit hg hL hr hk (hu _ hz) (hu t ht)
    (fun n => hf n _ hz) (fun n => hf n t ht) (hc _ hz) (hc t ht)
    hb hB (fun n => he n t ht)

end Glass
