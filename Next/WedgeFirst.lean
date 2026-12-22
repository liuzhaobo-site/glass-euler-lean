import Next.WedgeRange

open Set Metric
namespace Glass.ForwardGrid

theorem wedge_mono {T u d r : ℝ} (hu : u ≤ T) : wedge u d r ⊆ wedge T d r :=
  fun _ h => ⟨h.1,h.2.1,h.2.2.trans (sub_le_sub (sub_le_sub hu le_rfl) le_rfl)⟩

/-- No range assumption on Y at positive times. It suffices to have the
a priori estimate whenever the solution is strictly inside the larger ball. -/
theorem wedge_first {T d r ρ : ℝ} (hr : 0 < r) (hd : r < d) (hρ : 0 < ρ)
    {Y : Tilt.Plane → State} {z : State} (hc : ContinuousOn Y (wedge T d r))
    (h₀ : ∀ x, Y (0,x) ∈ closedBall z (ρ/2))
    (hi : ∀ u ≤ T, (∀ w ∈ wedge u d r, Y w ∈ ball z ρ) →
      ∀ w ∈ wedge u d r, Y w ∈ closedBall z (ρ/2)) :
    ∀ w ∈ wedge T d r, Y w ∈ closedBall z (ρ/2) := by
  let g := fun p : Tilt.Plane => Tilt.shift d (p.2,p.1)
  let f := fun p => dist (Y (g p)) z / ρ * r
  have hcont : ContinuousOn f (Tilt.strip 1 1 4 T d r) := by
    have hg : Continuous g := (Tilt.shift_smooth d).continuous.comp
      (continuous_snd.prodMk continuous_fst)
    have hdist : Continuous (fun y : State => dist y z / ρ * r) :=
      ((continuous_id.dist continuous_const).div_const ρ).mul continuous_const
    exact hdist.comp_continuousOn (hc.comp hg.continuousOn (fun _ hp => in_wedge hp))
  have hiff (p) : f p < r ↔ Y (g p) ∈ ball z ρ := by
    unfold f
    rw [mem_ball,mul_lt_iff_lt_one_left hr,div_lt_one hρ]
  have hstrict (u) (_hu : u ≤ T) (h : ∀ p ∈ Tilt.strip 1 1 4 u d r, f p < r) :
      ∀ w ∈ wedge u d r, Y w ∈ ball z ρ := by
    intro w hw
    obtain ⟨p,hp,hp'⟩ := wedge_preimage hw
    rw [← hp']
    exact (hiff p).mp (h p hp)
  apply hi T le_rfl
  apply hstrict T le_rfl
  apply Tilt.strip_first hr hd (show 3*r/4 < r by linarith only [hr]) hcont
  · intro p _ hp
    apply (hiff p).mpr
    have he : g p = (0,p.1) := by
      simp only [g,Tilt.shift,← hp]
      congr 1
      ring
    rw [he]
    exact closedBall_subset_ball (half_lt_self hρ) (h₀ p.1)
  · intro u hu h p hp
    have hh := mem_closedBall.mp (hi u hu (hstrict u hu h) (g p) (in_wedge hp))
    have hi' : dist (Y (g p)) z / ρ ≤ 1/2 :=
      (div_le_iff₀ hρ).mpr (by linarith only [hh])
    unfold f
    linarith only [mul_le_mul_of_nonneg_right hi' hr.le,hr]

end Glass.ForwardGrid
