import Next.RetainedBalance
import Next.EdgeProjection

open Finset Set
namespace Glass

variable {ι : Type*} [Fintype ι]

/-- Right-continuous spatial entropy deposited by one family. -/
noncomputable def retainedGain (γ : ℝ) (dst : ι → ι) (x l : ι → ℝ) (y : ℝ) : ℝ :=
  ∑ i, (Ico (min (x i) (x (dst i))) (max (x i) (x (dst i)))).indicator
    (fun _ => jump γ (l i)) y

theorem retained_gain {γ R : ℝ} (hg : 1 < γ) (hR : R ≤ 1/2)
    [DecidableEq ι] (dst : ι → ι) (l t x : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (ht : ∀ i, 0 < l i → t i < t (dst i))
    (hb : (∑ i, max (l i - inFlow dst l i) 0) ≤ R)
    (hx : (∀ i, 0 < l i → x i ≤ x (dst i)) ∨ (∀ i, 0 < l i → x (dst i) ≤ x i)) :
    (∀ y, |retainedGain γ dst x l y| ≤ 4*shockCoeff γ * R^3) ∧
    eVariationOn (retainedGain γ dst x l) Set.univ ≤ ENNReal.ofReal (4*shockCoeff γ * R^3) := by
  let w := jump γ ∘ l
  have hpos (i : ι) (hi : w i ≠ 0) : 0 < l i := by
    refine (hl i).lt_of_ne ?_
    intro he
    exact hi (by simp [w,← he])
  have hd := retained_balance hg hR dst l t hl ht hb
  obtain ⟨h₁,h₂⟩ := edge_projection dst x w
  have ha (y : ℝ) := (h₁ y).trans hd
  have hv := h₂.trans (ENNReal.ofReal_le_ofReal hd)
  rcases hx with hx|hx
  · have he : retainedGain γ dst x l = edgeGain dst x w := by
      funext y
      rw [edgeGain_forward dst x w (fun i hi => hx i (hpos i hi))]
      apply sum_congr rfl
      intro i hi
      rcases (hl i).eq_or_lt with h|h
      · simp [w,← h]
      rw [min_eq_left (hx i h),max_eq_right (hx i h)]
      rfl
    rw [he]
    exact ⟨ha,hv⟩
  · have he : retainedGain γ dst x l = fun y => -edgeGain dst x w y := by
      funext y
      rw [edgeGain_backward dst x w (fun i hi => hx i (hpos i hi)),neg_neg]
      apply sum_congr rfl
      intro i hi
      rcases (hl i).eq_or_lt with h|h
      · simp [w,← h]
      rw [min_eq_right (hx i h),max_eq_left (hx i h)]
      rfl
    rw [he]
    refine ⟨fun y => by simpa using ha y,le_trans ?_ hv⟩
    apply iSup_le
    rintro ⟨n,⟨φ,hφ,hm⟩⟩
    simpa only [edist_neg_neg] using
      eVariationOn.sum_le (f := edgeGain dst x w) (n := n) hφ hm

end Glass

