import Next.LiftStrip
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! §6.2. The closed tilted wedge determines derivatives even at
its edges and vertices. Points are ordered as (tilted time, position). -/
open Set
namespace Glass.ForwardGrid

theorem wedge_unique {T d r : ℝ} (hT : 4 < T) (hd : r < d) :
    UniqueDiffOn ℝ (wedge T d r) := by
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb hab
    obtain ⟨hx₁,hx₂,hx₃⟩ := hx
    obtain ⟨hy₁,hy₂,hy₃⟩ := hy
    change a*x.2+b*y.2 ≤ 1 ∧ 0 ≤ a*x.1+b*y.1 ∧
      a*x.1+b*y.1 ≤ T-4-(d-r)*(1-(a*x.2+b*y.2))
    refine ⟨?_,add_nonneg (mul_nonneg ha hx₂) (mul_nonneg hb hy₂),?_⟩
    · linarith only [hab,mul_le_mul_of_nonneg_left hx₁ ha,mul_le_mul_of_nonneg_left hy₁ hb]
    · have he : (a+b)*(T-4-(d-r)) = 1*(T-4-(d-r)) := by rw [hab]
      linarith only [he,mul_le_mul_of_nonneg_left hx₃ ha,mul_le_mul_of_nonneg_left hy₃ hb]
  · let s : Set Tilt.Plane := {w | w.2 < 1} ∩ {w | 0 < w.1} ∩
      {w | w.1 < T-4-(d-r)*(1-w.2)}
    have hs : IsOpen s :=
      ((isOpen_lt continuous_snd continuous_const).inter
        (isOpen_lt continuous_const continuous_fst)).inter
        (isOpen_lt continuous_fst (by fun_prop))
    have hsub : s ⊆ wedge T d r := by
      rintro w ⟨⟨hx,ht⟩,hu⟩
      exact ⟨hx.le,ht.le,hu.le⟩
    let θ := (T-4)/4
    have ht : 0 < θ := div_pos (sub_pos.mpr hT) (by norm_num)
    have hp := sub_pos.mpr hd
    refine ⟨(θ,1-θ/(d-r)),interior_maximal hsub hs ?_⟩
    refine ⟨⟨sub_lt_self _ (div_pos ht hp),ht⟩,?_⟩
    change θ < T-4-(d-r)*(1-(1-θ/(d-r)))
    rw [sub_sub_cancel,mul_div_cancel₀ _ hp.ne']
    unfold θ
    linarith

end Glass.ForwardGrid
