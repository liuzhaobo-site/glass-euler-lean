import Next.RiemannStates
import Paper.Sections.ShockEntropy

open Real
namespace Glass

/-- The sign switches the left and right states. To apply the entropy
criterion, extend the shock branch alone to a full Hugoniot curve. -/
theorem wave_entropy {γ ε : ℝ} (hg : 1 < γ) (he : ε = -1 ∨ ε = 1)
    {E Q : State → ℝ} (h : EntropyPair γ E Q) (q v S : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    let u := waveState γ ε q v S s
    let p := gasState γ q v S
    0 ≤ ε * (Q u - Q p - (ε * acousticC γ q S * chi γ s) * (E u-E p)) := by
  intro u p
  let c := fun b => ε * acousticC γ q S * chi γ b
  let U := fun b => gasState γ (q+b) (v + (exp (q+b)-exp q)/c b) (S+jump γ b)
  have hp : Physical γ p := gasState_physical hg q v S
  have hc (b : ℝ) : c b = ε * shockSpeed γ p b := by
    unfold c shockSpeed p
    rw [mul_assoc, acousticC_eq hg, gasState_pressure hg]
    rfl
  have hd : Differentiable ℝ c := by
    rw [funext hc]
    intro b
    have hb := (shockSpeed_smooth hg p).differentiable (by decide) b
    exact (hb.hasDerivAt.const_mul ε).differentiableAt
  have hu : Differentiable ℝ U := by
    intro b
    have hn : c b ≠ 0 := by
      rw [hc]
      exact mul_ne_zero (by rcases he with rfl|rfl <;> norm_num) (shockSpeed_pos hg hp b).ne'
    have hq := (hasDerivAt_id' b).const_add q
    have hv := (((hq.exp.sub_const (exp q)).div (hd b).hasDerivAt hn).const_add v)
    exact (gasState_deriv hq hv ((jump_deriv hg b).const_add S) γ).differentiableAt
  have hv (b) : Physical γ (U b) := gasState_physical hg _ _ _
  have hr (b) : flux γ (U b) - flux γ p = c b • (U b - p) := signed_gas_rh hg he q v S b
  have h₀ : U 0 = p := by simp [U,p]
  have hu' : u = U s := by
    have hw : ε * (exp q / acousticC γ q S) * wavePsi γ s = (exp (q+s)-exp q)/c s := by
      rw [wavePsi,ite_eq_left hs,exp_add]
      rcases he with rfl|rfl <;> simp [c,div_eq_mul_inv,mul_inv_rev] <;> ring
    unfold u waveState U
    rw [hw,max_eq_left hs]
  rw [hu']
  rcases he with rfl|rfl
  · have hm : Antitone c := by
      intro a b hab
      rw [hc,hc,neg_one_mul,neg_one_mul]
      exact neg_le_neg ((shockSpeed_strictMono hg hp).monotone hab)
    rw [neg_one_mul, neg_nonneg, sub_nonpos]
    exact shock_entropy_antitone hg hp hu hd hm h₀ hv hr h hs
  · have hm : Monotone c := by
      intro a b hab
      rw [hc,hc,one_mul,one_mul]
      exact (shockSpeed_strictMono hg hp).monotone hab
    rw [one_mul, sub_nonneg]
    exact shock_entropy hg hp hu hd hm h₀ hv hr h hs

end Glass
