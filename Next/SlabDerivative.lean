import Next.TiltSlab

/-! §6.2. A one-sided limit of ordered time increments at either edge. -/
open Set Filter
open scoped Topology
namespace Glass.Tilt

theorem slope_to_derivative {a b t T d r m σ x u w : ℝ} {f : Plane → ℝ}
    (hi : (x,u,u) ∈ slab a b t T d r) (hg : t-d*(x-a) < T-r*(x-a))
    (hd : HasDerivAt (fun y => f (x,y)) w u)
    (he : ∀ p ∈ slab a b t T d r,
      σ*(f (p.1,p.2.2)-f (p.1,p.2.1)-m*(p.2.2-p.2.1)) ≤ 0) :
    σ*(w-m) ≤ 0 := by
  let g := fun y : ℝ => σ*(f (x,y)-m*y)
  have hd' : HasDerivAt g (σ*(w-m)) u := by
    simpa only [mul_one,g,Pi.sub_apply] using!
      (hd.sub ((hasDerivAt_id' u).const_mul m)).const_mul σ
  have hmono : AntitoneOn g (Icc (t-d*(x-a)) (T-r*(x-a))) := by
    intro y hy z hz hyz
    have h := he (x,y,z) ⟨hi.1,hy.1,hyz,hz.2⟩
    change σ*(f (x,z) - f (x,y) - m*(z-y)) ≤ 0 at h
    unfold g
    linarith only [h]
  have hu : u ∈ Icc (t-d*(x-a)) (T-r*(x-a)) := ⟨hi.2.1,hi.2.2.2⟩
  rcases hu.2.lt_or_eq with hlt | heq
  · apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
      (show u ∉ Ioi u from lt_irrefl u)).mp hd'.hasDerivWithinAt)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin]
      with z hz hzu
    change u < z at hzu
    change z < T-r*(x-a) at hz
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hmono hu ⟨hu.1.trans hzu.le,hz.le⟩ hzu.le))
      (sub_nonneg.mpr hzu.le)
  · have hlo : t-d*(x-a) < u := hg.trans_eq heq.symm
    apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
      (show u ∉ Iio u from lt_irrefl u)).mp hd'.hasDerivWithinAt)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlo), self_mem_nhdsWithin]
      with z hz hzu
    change z < u at hzu
    change t-d*(x-a) < z at hz
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hmono ⟨hz.le,hzu.le.trans hu.2⟩ hu hzu.le))
      (sub_nonpos.mpr hzu.le)

end Glass.Tilt
