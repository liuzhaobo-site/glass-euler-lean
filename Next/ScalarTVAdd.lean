import Next.MeanBounds

open Set
namespace Glass

theorem scalar_tv_add (u v : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => u x + v x) s ≤ eVariationOn u s + eVariationOn v s := by
  apply iSup_le
  rintro ⟨n,⟨w,hw,hm⟩⟩
  refine le_trans ?_ (add_le_add (eVariationOn.sum_le (f := u) (n := n) hw hm)
    (eVariationOn.sum_le (f := v) (n := n) hw hm))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  dsimp only
  rw [edist_dist,edist_dist,edist_dist,
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
  exact ENNReal.ofReal_le_ofReal (dist_add_add_le _ _ _ _)

theorem scalar_tv_add_toReal {u v : ℝ → ℝ} {s : Set ℝ} {M : ℝ}
    (hu : BoundedVariationOn u s) (hv : eVariationOn v s ≤ ENNReal.ofReal M) (hM : 0 ≤ M) :
    BoundedVariationOn (fun x => u x + v x) s ∧
      (eVariationOn (fun x => u x + v x) s).toReal ≤ (eVariationOn u s).toReal + M := by
  have h := (scalar_tv_add u v s).trans (add_le_add le_rfl hv)
  have hn : eVariationOn u s + ENNReal.ofReal M ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hu,ENNReal.ofReal_ne_top⟩
  refine ⟨ne_top_of_le_ne_top hn h,?_⟩
  simpa only [ENNReal.toReal_add hu ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hM]
    using ENNReal.toReal_mono hn h

end Glass
