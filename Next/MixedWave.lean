import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.Abel

open Set Metric
open scoped NNReal

namespace Glass

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bound on the first derivative's Lipschitz constant gives a product
bound on the defect of superposing two waves, including either zero wave. -/
theorem mixed_wave_of_lip {K : Set X} {F : (ℝ × ℝ) × X → E} {r : ℝ} {C : ℝ≥0}
    (hf : ∀ z ∈ (Icc (-r) r ×ˢ Icc (-r) r) ×ˢ K, DifferentiableAt ℝ F z)
    (hC : LipschitzOnWith C (fderiv ℝ F) ((Icc (-r) r ×ˢ Icc (-r) r) ×ˢ K))
    {p : X} (hp : p ∈ K) {x y : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) :
    ‖F ((x,y),p) - F ((x,0),p) - F ((0,y),p) + F ((0,0),p)‖ ≤ (C : ℝ) * |x| * |y| := by
  let I := Icc (-r) r
  have hr := (abs_nonneg x).trans hx
  have h₀ : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr hr, hr⟩
  let D := fderiv ℝ F
  let e : (ℝ × ℝ) × X := ((0,1),0)
  have he : ‖e‖ = 1 := by simp [e, Prod.norm_def]
  have hder (a : ℝ) (ha : a ∈ I) (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun u : ℝ => F ((a,u),p)) (D ((a,t),p) e) t := by
    have hh : HasDerivAt (fun u : ℝ => ((a,u),p)) e t :=
      ((hasDerivAt_const t a).prodMk (hasDerivAt_id' t)).prodMk (hasDerivAt_const t p)
    exact (hf ((a,t),p) ⟨⟨ha,ht⟩,hp⟩).hasFDerivAt.comp_hasDerivAt
      (f := fun u : ℝ => ((a,u),p)) t hh
  let G (t : ℝ) := F ((x,t),p) - F ((0,t),p)
  let G' (t : ℝ) := D ((x,t),p) e - D ((0,t),p) e
  have hg (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt G (G' t) I t :=
    ((hder x (abs_le.mp hx) t ht).sub (hder 0 h₀ t ht)).hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ I) : ‖G' t‖ ≤ (C : ℝ) * |x| := by
    have hd := hC.dist_le_mul ((x,t),p) ⟨⟨abs_le.mp hx,ht⟩,hp⟩
      ((0,t),p) ⟨⟨h₀,ht⟩,hp⟩
    have hdist : dist ((x,t),p) ((0,t),p) = |x| := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_left (abs_nonneg x)]
    rw [hdist, dist_eq_norm_sub] at hd
    have h := (D ((x,t),p) - D ((0,t),p)).le_opNorm e
    rw [he, mul_one] at h
    exact h.trans hd
  have h := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le hg hb h₀ (abs_le.mp hy)
  have hEq : F ((x,y),p) - F ((x,0),p) - F ((0,y),p) + F ((0,0),p) = G y - G 0 := by
    unfold G
    abel
  rw [hEq]
  simpa only [sub_zero, Real.norm_eq_abs] using h

/-- A common square of amplitudes and a common constant for a compact
set of base states. Joint twice differentiability is only needed locally. -/
theorem mixed_wave_compact {K : Set X} {F : (ℝ × ℝ) × X → E}
    (hK : IsCompact K) (hf : ∀ p ∈ K, ContDiffAt ℝ 2 F ((0,0),p)) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K, ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
      ‖F ((x,y),p) - F ((x,0),p) - F ((0,y),p) + F ((0,0),p)‖ ≤ C * |x| * |y| := by
  let U := {z | ContDiffAt ℝ 2 F z}
  let S := ({(0,0)} : Set (ℝ × ℝ)) ×ˢ K
  have hs : IsCompact S := isCompact_singleton.prod hK
  have hu : S ⊆ interior U := by
    rintro ⟨w,p⟩ ⟨hw,hp⟩
    change w = (0,0) at hw
    subst w
    exact mem_interior_iff_mem_nhds.mpr ((hf p hp).eventually (by decide))
  obtain ⟨r,hr,hsub⟩ := hs.exists_cthickening_subset_open isOpen_interior hu
  let I := Icc (-r) r
  let T := (I ×ˢ I) ×ˢ K
  have hT : IsCompact T := (isCompact_Icc.prod isCompact_Icc).prod hK
  have ht : ∀ z ∈ T, ContDiffAt ℝ 2 F z := by
    rintro ⟨⟨x,y⟩,p⟩ ⟨⟨hx,hy⟩,hp⟩
    have hh : ((0,0),p) ∈ S := ⟨rfl,hp⟩
    have hdist : dist ((x,y),p) (((0,0) : ℝ × ℝ),p) ≤ r := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
      exact max_le (max_le (abs_le.mpr hx) (abs_le.mpr hy)) hr.le
    exact interior_subset (hsub (mem_cthickening_of_dist_le _ _ _ _ hh hdist))
  have hl : LocallyLipschitzOn T (fderiv ℝ F) := by
    intro z hz
    have hh : ContDiffAt ℝ 1 (fderiv ℝ F) z := (ht z hz).fderiv_right (by decide)
    obtain ⟨C,s,hs',hc⟩ := hh.exists_lipschitzOnWith
    exact ⟨C,s,mem_nhdsWithin_of_mem_nhds hs',hc⟩
  obtain ⟨C,hC⟩ := hl.exists_lipschitzOnWith_of_compact hT
  refine ⟨r,(C : ℝ)+1,hr,add_pos_of_nonneg_of_pos C.coe_nonneg one_pos,?_⟩
  intro p hp x y hx hy
  exact (mixed_wave_of_lip (F := F) (K := K) (r := r)
    (fun z hz => (ht z hz).differentiableAt (by decide)) hC hp hx hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (abs_nonneg x)) (abs_nonneg y))

theorem mixed_wave {F : ℝ × ℝ → E} (hf : ContDiffAt ℝ 2 F (0,0)) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
      ‖F (x,y) - F (x,0) - F (0,y) + F (0,0)‖ ≤ C * |x| * |y| := by
  obtain ⟨r,C,hr,hC,h⟩ := mixed_wave_compact (K := {(0 : ℝ)}) (F := F ∘ Prod.fst)
    isCompact_singleton (fun p _ => hf.comp ((0,0),p) contDiffAt_fst)
  exact ⟨r,C,hr,hC,h 0 rfl⟩

end Glass
