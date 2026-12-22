import Next.RemainderLimit

open Filter Set
open scoped Topology

namespace Glass.Tilt

/-- Each tolerance can have its own cutoff. The positive part of the
rescaling defect is then a single error function tending to zero. -/
theorem small_remainder {E : ℝ → ℝ} {k C : ℝ} (hk : 0 ≤ k) (hk' : k < 1)
    (hm : MonotoneOn E (Ioi 0)) (hn : ∀ x > 0, 0 ≤ E x)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝[>] (0 : ℝ), E x ≤ C*ε + k * E (3*x)) :
    Tendsto E (𝓝[>] 0) (𝓝 0) := by
  let err := fun x => max (E x - k * E (3*x)) 0
  refine remainder_zero (ε := err) hk hk' hm hn ?_ ?_
  · refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro y hy
      exact Eventually.of_forall fun x => lt_of_lt_of_le hy (le_max_right _ _)
    · intro y hy
      have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hC : Tendsto (fun x : ℝ => C*x) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using hi.const_mul C
      have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
      obtain ⟨ε,hε,hsmall⟩ := (hp.and ((tendsto_order.mp hC).2 y hy)).exists
      filter_upwards [hb ε hε] with x hx
      exact max_lt (lt_of_le_of_lt (sub_le_iff_le_add.mpr hx) hsmall) hy
  · exact Eventually.of_forall fun x =>
      sub_le_iff_le_add.mp (le_max_left (E x - k * E (3*x)) 0)

end Glass.Tilt
