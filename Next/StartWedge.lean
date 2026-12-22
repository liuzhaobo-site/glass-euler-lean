import Next.LocalStep

open Set Filter Metric
open scoped Topology
namespace Glass.ForwardGrid

variable {γ d r : ℝ} {g : State → State} {Y : Tilt.Plane → State} {V : ℝ → State}

theorem start_wedge (hr : r < d)
    (hi : ∀ᶠ x in 𝓝 (1:ℝ), Y (0,x) = V x)
    (hp : ∀ᶠ w in 𝓝 ((0,1) : Tilt.Plane), Tilt.TiltedAt γ g Y w) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ Z, evolves γ d r (4+τ) g V Z := by
  let Z := fun w : Tilt.Plane => if w.1 = 0 then V w.2 else Y w
  have hZY : Z =ᶠ[𝓝 ((0,1) : Tilt.Plane)] Y := by
    have h' : ∀ᶠ w in 𝓝 ((0,1) : Tilt.Plane), Y (0,w.2) = V w.2 :=
      (continuous_snd.tendsto ((0,1) : Tilt.Plane)).eventually (p := fun x => Y (0,x) = V x) hi
    filter_upwards [h'] with w hw
    unfold Z
    split
    · next h => exact hw.symm.trans (congrArg Y (Prod.ext h.symm rfl))
    · rfl
  have hZ : ∀ᶠ w in 𝓝 ((0,1) : Tilt.Plane), Tilt.TiltedAt γ g Z w := by
    filter_upwards [hp,eventually_eventually_nhds.mpr hZY] with w hw he
    have he' : Z =ᶠ[𝓝 w] Y := he
    refine ⟨hw.1.congr_of_eventuallyEq he',?_⟩
    rw [he'.eq_of_nhds,he'.fderiv_eq]
    exact hw.2
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hZ
  have hd := sub_pos.mpr hr
  let τ := min (ε/2) ((d-r)*(ε/2))
  refine ⟨τ,by unfold τ; positivity,Z,fun x => by simp [Z],?_⟩
  intro w hw
  apply hball
  have h₁ := mul_nonneg hd.le (sub_nonneg.mpr hw.1)
  have h₂ : τ ≤ ε/2 := min_le_left _ _
  have h₃ : τ ≤ (d-r)*(ε/2) := min_le_right _ _
  have h₄ : 1-w.2 ≤ ε/2 :=
    le_of_mul_le_mul_left (by linarith only [hw.2.1,hw.2.2,h₃]) hd
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  rw [sub_zero,abs_of_nonneg hw.2.1,abs_of_nonpos (sub_nonpos.mpr hw.1)]
  exact ⟨by linarith only [hε,h₂,h₁,hw.2.2],by linarith only [hε,h₄]⟩

end Glass.ForwardGrid

