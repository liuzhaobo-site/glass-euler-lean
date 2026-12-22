import Next.ForwardGrid
import Paper.Sections.InterpError

/-! §6.2. The error estimates use the actual shift selected by the
joint update, so the terminal entropy is exactly the one in Output. -/

open Set MeasureTheory
namespace Glass.ForwardGrid

variable {n : ℕ} {c b R : ℝ} {G : ForwardGrid n c b} {a : G.Input}

theorem Input.shift_tv (a : G.Input) (s : Set ℝ) :
    eVariationOn (fun t => a.S t - a.z) s = eVariationOn a.S s := by
  simp only [eVariationOn,edist_eq_enorm_sub,sub_sub_sub_cancel_right]

theorem Ready.error (h : G.Ready R a) (hn : 0 < n) (hR : 0 ≤ R)
    {f : ℝ → ℝ × ℝ} {g : ℝ → ℝ}
    (hf : BoundedVariationOn f (Ioo 0 1)) (hg : BoundedVariationOn g (Ioo 0 1))
    (hu : G.u a.x = midSamples n f) (ho : G.out a.x = midSamples n g) :
    (∫ t in Ioo (0:ℝ) 1, ‖middleInterp (G.u a.x) t - f t‖) ≤
        2 * (eVariationOn f (Ioo 0 1)).toReal / (n+1:ℝ) ∧
    (∫ t in Ioo (0:ℝ) 1, ‖(a.S t - a.z) - g t‖) ≤
        ((eVariationOn g (Ioo 0 1)).toReal + R*b^6) / (n+1:ℝ) := by
  have hN : 2 ≤ n+1 := by omega
  refine ⟨hu.symm ▸ middleInterp_l1 hN hf,?_⟩
  obtain ⟨_,_,_,_,_,hS,_,he⟩ := h
  have hv := (eVariationOn.mono a.S (subset_univ (Ioo 0 1))).trans hS
  have hs : BoundedVariationOn a.S (Ioo 0 1) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  have hs' : BoundedVariationOn (fun t => a.S t - a.z) (Ioo 0 1) := by
    rw [BoundedVariationOn,a.shift_tv]
    exact hs
  have hm (i : ℕ) (hi : i < n+1) :
      midMean (n+1) i (fun t => a.S t - a.z) = midMean (n+1) i g := by
    have he' : midMean (n+1) i a.S = midMean (n+1) i g + a.z := by
      rw [ho] at he
      exact he ⟨i,hi⟩
    simp only [sub_eq_add_neg,midMean_shift hN hi hs,he',add_neg_cancel_right]
  refine (midMean_match_l1 hN hs' hg hm).trans ?_
  rw [a.shift_tv,add_comm (eVariationOn a.S _).toReal,Nat.cast_add,Nat.cast_one]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq
      (ENNReal.toReal_ofReal (by positivity)))) (by positivity)

end Glass.ForwardGrid
