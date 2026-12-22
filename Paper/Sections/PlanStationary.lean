import Paper.Sections.MeshPlan
import Paper.Sections.MeshStationary

/-! §§6, 8.5. The stationary density has compact support strictly inside
the two constant tails. The same estimate holds at every trial time. -/
open Set
open scoped ContDiff
namespace Glass.MeshPlan
variable {ι κ ν : Type} [Fintype ν] {H w : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν} {c : ν → ℝ} {J : Finset ι} {O : Finset κ}
    {φ : ℝ → ℝ}

theorem stationary_regular_at (hm : MeshPlan a d k P c J O φ w)
    {t : ℝ} (ht : t ∈ Icc 0 H) (hc : ∀ r, c r ∈ Icc (-(1:ℝ)/8) (9/8)) :
    ContDiff ℝ ∞ (bandDensity k.X k.m k.φ t) ∧
    tsupport (bandDensity k.X k.m k.φ t) ⊆ Ioo (-(1:ℝ)/4) (5/4) := by
  let f (r : ν) := fun x => leafShape φ (2*w) (x-c r)
  have he : bandDensity k.X k.m k.φ t = fun x => ∑ r, k.m r t * f r x := by
    funext x
    exact Finset.sum_congr rfl fun r _ => by
      rw [(hm.stationary r).2.1,(hm.stationary r).2.2 t ht]
  rw [he]
  constructor
  · have hw : 0 < 2*w := mul_pos (by norm_num) hm.small.1
    exact ContDiff.sum fun r _ => contDiff_const.mul
      (leafShape_translate hm.kernel hw (c r)).1
  · refine Subset.trans (b := ⋃ r, tsupport (f r)) ?_
      (iUnion_subset fun r => leafShape_stationary_support hm.kernel hm.small.1 hm.small.2 (hc r))
    apply closure_minimal _ (isClosed_iUnion_of_finite fun r => isClosed_tsupport (f r))
    intro x hx
    change (∑ r, k.m r t * f r x) ≠ 0 at hx
    obtain ⟨r,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact mem_iUnion.mpr ⟨r,subset_tsupport (f r) (right_ne_zero_of_mul hr)⟩

theorem stationary_regular (hm : MeshPlan a d k P c J O φ w) (hH : 0 ≤ H)
    (hc : ∀ r, c r ∈ Icc (-(1:ℝ)/8) (9/8)) (_hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (bandDensity k.X k.m k.φ H) ∧
    Function.support (bandDensity k.X k.m k.φ H) ⊆ Ioo (-(1:ℝ)/4) (5/4) := by
  have h := hm.stationary_regular_at (right_mem_Icc.mpr hH) hc
  exact ⟨h.1,(subset_tsupport _).trans h.2⟩

end Glass.MeshPlan
