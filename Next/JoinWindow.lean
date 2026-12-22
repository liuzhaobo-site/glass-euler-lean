import Next.AcousticNear
import Next.SampleTail
import Paper.Sections.SliceLimit
import Paper.Sections.WaitBudget

open Set MeasureTheory
namespace Glass

private theorem padded_window {p : State} {a : ℝ} {f : Profile}
    (ha : 0 ≤ a) (hf : Near 1 p a f) :
    ∃ u : Profile, SliceEq 1 f u ∧ u 0 = p ∧ u 1 = p ∧
      (∀ x, ‖u x - p‖ ≤ a) ∧ eVariationOn u univ ≤ ENNReal.ofReal (4*a) := by
  obtain ⟨g,he,hg,hv⟩ := small_rep ha hf
  let u := fun x => if x ∈ Ioo (0:ℝ) 1 then g x else p
  have h (x : ℝ) : ‖u x - p‖ ≤ a := by
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · simpa only [u,ite_eq_left hx] using hg x
    · simpa only [u,ite_eq_right hx,sub_self,norm_zero] using ha
  have hu : EqOn u g (Ioo 0 1) := fun _ hx => ite_eq_left hx
  refine ⟨u,?_,by simp [u],by simp [u],h,?_⟩
  · unfold SliceEq dx at he ⊢
    filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with x hx hmem
    exact hx.trans (hu hmem).symm
  · rw [show 4*a = 2*a+2*a by ring]
    exact tail_variation ha (by positivity) (fun _ hx => ite_eq_right hx) h
      ((eVariationOn.congr hu).le.trans hv)

/-- Glue two essential BV profiles at the unit cut. Representatives with
both endpoints equal to p agree at the cut, including for zero budgets. -/
theorem join_window {p : State} {a b : ℝ} {f g : Profile} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : Near 1 p a f) (hg : Near 1 p b g) :
    Near 2 p (5*(a+b)) (fun x => if x < 1 then f x else g (x-1)) := by
  obtain ⟨u,hu,_,hu₁,hua,huv⟩ := padded_window ha hf
  obtain ⟨v,hv,hv₀,_,hva,hvv⟩ := padded_window hb hg
  let w := fun x : ℝ => if x < 1 then u x else v (x-1)
  have h₁ : EqOn w u (Icc 0 1) := by
    intro x hx
    rcases hx.2.eq_or_lt with rfl|hlt
    · simp [w,hv₀,hu₁]
    · exact ite_eq_left hlt
  have h₂ : EqOn w (v ∘ fun x => x-1) (Icc 1 2) :=
    fun _ hx => ite_eq_right (not_lt.mpr hx.1)
  have hw : Near 2 p (5*(a+b)) w := by
    refine near_limit (a := a+b) ⟨add_nonneg ha hb,by linarith⟩ ?_ ?_
    · intro x
      unfold w
      split
      · exact (hua x).trans (le_add_of_nonneg_right hb)
      · exact (hva _).trans (le_add_of_nonneg_left ha)
    · have he := eVariationOn.Icc_add_Icc w (zero_le_one : (0:ℝ) ≤ 1)
        (show (1:ℝ) ≤ 2 by norm_num) (mem_univ (1:ℝ))
      simp only [univ_inter] at he
      refine (eVariationOn.mono w Ioo_subset_Icc_self).trans ?_
      rw [← he,eVariationOn.congr h₁,eVariationOn.congr h₂,
        show 5*(a+b)-(a+b) = 4*a+4*b by ring,
        ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add ((eVariationOn.mono u (subset_univ _)).trans huv)
        ((eVariationOn.comp_le_of_monotoneOn v (fun x : ℝ => x-1)
          (fun _ _ _ _ h => sub_le_sub h le_rfl) (mapsTo_univ _ _)).trans hvv)
  refine near_slice_eq hw ?_
  have hmap : MapsTo (fun x : ℝ => x + -1) (Ioo 1 2) (Ioo 0 1) := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  have ht : ∀ᵐ x ∂volume.restrict (Ioo (1:ℝ) 2), g (x-1) = v (x-1) :=
    ((measurePreserving_add_right volume (-1 : ℝ)).quasiMeasurePreserving.restrict
      hmap).ae_eq_comp hv
  unfold SliceEq dx at hu ⊢
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hu,
    (ae_restrict_iff' measurableSet_Ioo).mp ht,volume.ae_ne (1:ℝ)] with x hx hy hn hmem
  rcases lt_or_gt_of_ne hn with h|h
  · simp only [w,ite_eq_left h,(hx ⟨hmem.1,h⟩)]
  · simp only [w,ite_eq_right (not_lt.mpr h.le),(hy ⟨h,hmem.2⟩)]

end Glass
