import Next.InitialOscillation
import Next.TiltScale
import Next.QuantitativeChart

open Real Set Metric
namespace Glass.ForwardGrid
variable {γ : ℝ}

theorem initial_chart (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η K κ L : ℝ, 0 < δ ∧ 0 < η ∧ 0 < K ∧ 0 < κ ∧ 0 < L ∧
    ∀ {n j : ℕ} {c b D : ℝ} {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2*(R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    let U := fun x => postMap hg (a.param x)
    let V := fun x => tiltMap hg (a.param x)
    ∃ e : OpenPartialHomeomorph State State, (∀ x, e x = gammaFlux γ b x) ∧
      closedBall (V (-1/4)) (κ*b^2) ⊆ e.target ∧
      (∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y ∧
        ‖fderiv ℝ e.symm y‖ ≤ K/b) ∧
      ∀ x, U x ∈ e.source ∧ V x ∈ closedBall (V (-1/4)) (κ*b^2) ∧
        e.symm (V x) = U x ∧ ∀ y, dist (V x) (V y) ≤ L*b^6 := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨ρ,K,m,κ,hρ,hK,hm,hκ,hchart⟩ := gammaFlux_ball hg hp
  obtain ⟨η,L,hη,hL,hosc⟩ := initial_oscillation hg hC hr hρ
  obtain ⟨η',hη',hscale⟩ := tilt_scale hm hκ hL
  obtain ⟨δ,hδ,hnear⟩ := strength_near hg
  refine ⟨min δ 1,min η (min η' (1/4)),K,κ,L,lt_min hδ one_pos,
    lt_min hη (lt_min hη' (by norm_num)),hK,hκ,hL,?_⟩
  intro n j c b D G a h he hn hc hc' hb hb' hu hs U V
  obtain ⟨h₁,h₂,h₃⟩ := show b ≤ η ∧ b ≤ η' ∧ b ≤ 1/4 by
    simpa only [le_min_iff] using hb'
  have hb₁ : b ≤ 1 := by linarith
  have hle := mul_le_of_le_one_left hb.le (min_le_right δ 1)
  have hle' := mul_le_mul_of_nonneg_right (min_le_left δ 1) hb.le
  have ht := hosc h he hn hc hc' hb hb₁ h₁ (hu.trans hle) (hs.trans hle)
  obtain ⟨hq,hS⟩ := h.bounds he hn hr (-1/4)
  have hd := (hnear hb h₃ (hq.trans (hu.trans hle')) (hS.trans (hs.trans hle'))).2
  have hgap : 1 / √(γ*pressure γ (U (-1/4))/U (-1/4) 0) < (1-b/32)/chi γ b :=
    post_gap hg hb h₃ hd
  obtain ⟨e,heq,hsrc,htgt,hinv⟩ := hchart (ht (-1/4) 0).1 hb hb₁ hgap
  obtain ⟨h₄,h₅⟩ := hscale b hb hb₁ h₂
  refine ⟨e,heq,htgt,hinv,?_⟩
  intro x
  have hx : U x ∈ e.source := by
    rw [hsrc]
    exact mem_ball.mpr ((ht x (-1/4)).2.1.trans_lt h₄)
  refine ⟨hx,mem_closedBall.mpr ((ht x (-1/4)).2.2.trans h₅),?_,
    fun y => (ht x y).2.2⟩
  change e.symm (gammaFlux γ b (U x)) = U x
  rw [← heq]
  exact e.left_inv hx

end Glass.ForwardGrid
