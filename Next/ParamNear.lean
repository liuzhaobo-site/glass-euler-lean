import Next.TraceThreshold

open Real Set Metric Filter
open scoped Topology
noncomputable section
namespace Glass.ForwardGrid

def refParam (γ : ℝ) : ShockParam := (0,0,entropy γ (reference γ))

variable {γ : ℝ}

theorem param_near (hg : 1 < γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {n j : ℕ} {c b C D R : ℝ}
    {G : ForwardGrid n c b} {a : G.Input}, G.Ready R a → G.Estimates γ C D j →
    0 < n → 0 ≤ R → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ b →
    2*(R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ b →
    ∀ x, dist (a.param x) (refParam γ) < ε := by
  have ht : Tendsto (jump γ) (𝓝 0) (𝓝 0) := by
    simpa only [jump_zero] using (jump_deriv hg 0).continuousAt.tendsto
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ht (ball_mem_nhds _ (half_pos hε)))
  refine ⟨min r (ε/2),lt_min hr (half_pos hε),?_⟩
  intro n j c b C D R G a h he hn hR hb hb' hu hz x
  have hb₁ := (le_min_iff.mp hb').2
  have hj : jump γ b ∈ ball (0:ℝ) (ε/2) :=
    hs (show b ∈ closedBall (0:ℝ) r by
      rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_pos hb]
      exact (le_min_iff.mp hb').1)
  rw [mem_ball,Real.dist_eq,sub_zero] at hj
  have hu' := (he.trace_bound a x).trans hu
  have hz' := (h.bounds he hn hR x).2.trans hz
  rw [Input.param,refParam,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,
    Real.dist_eq,sub_zero,abs_of_pos hb,dist_zero_right,Real.dist_eq]
  refine ⟨by linarith only [hb₁,hε],by linarith only [hu',hb₁,hε],?_⟩
  rw [abs_lt]
  constructor <;> linarith only [abs_le.mp hz',abs_lt.mp hj,hb₁]

end Glass.ForwardGrid
