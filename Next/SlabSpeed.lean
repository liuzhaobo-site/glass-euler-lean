import Next.TiltSlab
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A uniform one-sided speed bound on ordered times. The projection of
the slab contains both endpoints of each time interval, including the top. -/
open Set
namespace Glass.Tilt

variable {a b t T d r : ℝ}

theorem slab_speed (hr : 0 < r) (hd : r < d) {speed : Bool → Plane → ℝ}
    (hs : ∀ i, ∀ p ∈ slab a b t T d r, ContDiffAt ℝ 1 (speed i) (p.1,p.2.1)) :
    ∃ L : ℝ, ∀ i, ∀ p ∈ slab a b t T d r, p.2.1 < p.2.2 →
      -(L*(p.2.2-p.2.1)) < speed i (p.1,p.2.2) - speed i (p.1,p.2.1) := by
  let π := fun p : ℝ × ℝ × ℝ => (p.1,p.2.1)
  let D := π '' slab a b t T d r
  have hc : IsCompact D :=
    (slab_compact a b t T hr hd).image (continuous_fst.prodMk continuous_snd.fst)
  have hl (i : Bool) : LocallyLipschitzOn D (speed i) := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨K,U,hU,hu⟩ := (hs i p hp).exists_lipschitzOnWith
    exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hU,hu⟩
  choose K hK using fun i => (hl i).exists_lipschitzOnWith_of_compact hc
  let M := max (K false : ℝ) (K true : ℝ)
  refine ⟨M+1,?_⟩
  intro i p hp h
  have h₀ : (p.1,p.2.1) ∈ D := ⟨p,hp,rfl⟩
  have h₁ : (p.1,p.2.2) ∈ D :=
    ⟨(p.1,p.2.2,p.2.2),⟨hp.1,hp.2.1.trans h.le,le_rfl,hp.2.2.2⟩,rfl⟩
  have hk : (K i : ℝ) ≤ M := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hv := (hK i).dist_le_mul _ h₁ _ h₀
  have he : dist (p.1,p.2.2) (p.1,p.2.1) = p.2.2-p.2.1 := by
    simp only [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_pos (sub_pos.mpr h),
      max_eq_right (sub_nonneg.mpr h.le)]
  rw [he,Real.dist_eq] at hv
  exact (neg_lt_neg (mul_lt_mul_of_pos_right (hk.trans_lt (lt_add_one M))
    (sub_pos.mpr h))).trans_le (abs_le.mp hv).1

end Glass.Tilt
