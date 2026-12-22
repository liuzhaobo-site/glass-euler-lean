import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Monotone

open Filter Set
open scoped Topology

namespace Glass.Tilt

/-- A rescaled remainder inequality forces the monotone error envelope to vanish. -/
theorem remainder_zero {E ε : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k) (hk' : k < 1)
    (hm : MonotoneOn E (Ioi 0)) (hn : ∀ x > 0, 0 ≤ E x)
    (he : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (hb : ∀ᶠ x in 𝓝[>] (0 : ℝ), E x ≤ ε x + k * E (3*x)) :
    Tendsto E (𝓝[>] 0) (𝓝 0) := by
  let L := sInf (E '' Ioi 0)
  have hlow : 0 ∈ lowerBounds (E '' Ioi 0) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hn x hx
  have hL : Tendsto E (𝓝[>] 0) (𝓝 L) := hm.tendsto_nhdsGT ⟨0,hlow⟩
  have hscale : Tendsto (fun x : ℝ => 3*x) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using hi.const_mul (3 : ℝ)
    · filter_upwards [self_mem_nhdsWithin] with x hx using
        mem_Ioi.mpr (mul_pos zero_lt_three (mem_Ioi.mp hx))
  have hle : L ≤ 0 + k * L :=
    le_of_tendsto_of_tendsto hL (he.add ((hL.comp hscale).const_mul k)) hb
  have hnn : 0 ≤ L := le_csInf ⟨E 1,1,mem_Ioi.mpr zero_lt_one,rfl⟩ hlow
  have hz : L = 0 := by
    by_contra hz
    have hpos := lt_of_le_of_ne hnn (Ne.symm hz)
    have hlt := mul_lt_mul_of_pos_right (show |k| < 1 by rwa [abs_of_nonneg hk]) hpos
    rw [zero_add] at hle
    rw [one_mul, abs_of_nonneg hk] at hlt
    exact hlt.not_ge hle
  rwa [hz] at hL

end Glass.Tilt
