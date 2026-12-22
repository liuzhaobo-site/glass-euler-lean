import Next.TiltMaximum

/-! §6.2. Strict decrease at a penalized maximum and removal of the
penalty by a right limit. -/

open Real Set Filter
open scoped Topology
namespace Glass.Tilt

theorem penalty_drop {A B m σ ε L x h u v X Y : ℝ}
    (ha : A ≤ 0) (hb : 0 ≤ B) (hm : m ≤ 0) (he : 0 < ε) (_hh : 0 < h)
    (hl : -(L*h) < v-u) (hs : v-u = -B*(X-Y))
    (ho : σ*(Y-m*h)-ε*exp (L*x)*h ≤ σ*(X-m*h)-ε*exp (L*x)*h) :
    σ*(A*(X-Y)-m*(v-u))-ε*exp (L*x)*(L*h+(v-u)) < 0 := by
  have hxy : 0 ≤ σ*(X-Y) := by linarith only [ho]
  have hcoef : A + m*B ≤ 0 := add_nonpos ha (mul_nonpos_of_nonpos_of_nonneg hm hb)
  have heq : σ*(A*(X-Y)-m*(v-u)) = (A + m*B) * (σ*(X-Y)) := by
    rw [hs]
    ring
  have hp : 0 < L*h+(v-u) := by linarith only [hl]
  rw [heq]
  exact sub_neg.mpr ((mul_nonpos_of_nonpos_of_nonneg hcoef hxy).trans_lt
    (mul_pos (mul_pos he (exp_pos _)) hp))

theorem penalty_limit {σ m X h L x : ℝ}
    (he : ∀ ε : ℝ, 0 < ε → σ*(X-m*h)-ε*exp (L*x)*h ≤ 0) :
    σ*(X-m*h) ≤ 0 := by
  let f := fun ε : ℝ => σ*(X-m*h)-ε*exp (L*x)*h
  have hc : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hc.continuousWithinAt
  have hd : ∀ᶠ ε in 𝓝[>] (0:ℝ), f ε ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using he ε hε
  simpa only [f,zero_mul,sub_zero] using le_of_tendsto ht hd

end Glass.Tilt
