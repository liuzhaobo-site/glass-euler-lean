import Next.TiltSmooth
import Next.TiltTail
import Next.TailDerivative

open Real Set Metric
open scoped ContDiff
namespace Glass.ForwardGrid
variable {γ : ℝ}

theorem cauchy_data (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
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
      (∀ y ∈ closedBall (V (-1/4)) (κ*b^2),
        TiltStrict γ b e.symm y ∧ ContDiffAt ℝ ∞ (flux γ ∘ e.symm) y) ∧
      ContDiff ℝ ∞ V ∧
      (∀ k : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedDeriv k V x‖ ≤ M) ∧
      (∀ x ≤ -1/4, V x = V (-1/4)) ∧ (∀ x ≥ 5/4, V x = V (5/4)) ∧
      ∀ x, U x ∈ e.source ∧ V x ∈ closedBall (V (-1/4)) (κ*b^2/2) ∧
        e.symm (V x) = U x ∧ ∀ y, dist (V x) (V y) ≤ L*b^6 := by
  obtain ⟨δ,η,K,κ,L,hδ,hη,hK,hκ,hL,hch⟩ := initial_chart hg hC hr
  obtain ⟨δ',hδ',hnear⟩ := strength_near hg
  obtain ⟨η',hη',hscale⟩ := tilt_scale one_pos (half_pos hκ) hL
  refine ⟨min δ δ',min η (min η' (1/4)),K,κ,L,lt_min hδ hδ',
    lt_min hη (lt_min hη' (by norm_num)),hK,hκ,hL,?_⟩
  intro n j c b D G a h he hn hc hc' hb hb' hu hs U V
  obtain ⟨h₁,h₂,h₃⟩ := show b ≤ η ∧ b ≤ η' ∧ b ≤ 1/4 by
    simpa only [le_min_iff] using hb'
  have hl := mul_le_mul_of_nonneg_right (min_le_left δ δ') hb.le
  have hl' := mul_le_mul_of_nonneg_right (min_le_right δ δ') hb.le
  obtain ⟨e,heq,htgt,hreg,hU⟩ := hch h he hn hc hc' hb h₁ (hu.trans hl) (hs.trans hl)
  have hcent : chi γ b < EulerSound γ (e.symm (V (-1/4))) := by
    rw [show e.symm (V (-1/4)) = U (-1/4) from (hU _).2.2.1]
    obtain ⟨hq,hS⟩ := h.bounds he hn hr (-1/4)
    have hd := (hnear hb h₃ (hq.trans (hu.trans hl')) (hS.trans (hs.trans hl'))).2
    have hgap : 1 / EulerSound γ (U (-1/4)) < (1-b/32)/chi γ b := post_gap hg hb h₃ hd
    have hp : Physical γ (U (-1/4)) := gasState_physical hg _ _ _
    have hpos : 0 < EulerSound γ (U (-1/4)) :=
      sqrt_pos.mpr (div_pos (mul_pos (zero_lt_one.trans hg) hp.2) hp.1)
    linarith only [(div_lt_div_iff₀ hpos (chi_pos hg b)).mp hgap,mul_pos hb hpos]
  have hstrict := strict_on_target hg heq (fun y hy =>
    ⟨(hreg y hy).1,(hreg y hy).2.1⟩) (by positivity : 0 < κ*b^2) htgt hcent
  obtain ⟨hV,hleft,hright⟩ := h.tilt_tail hg
  refine ⟨e,heq,htgt,hreg,?_,hV,tail_iterated_deriv_bound hV hleft hright,
    hleft,hright,?_⟩
  · intro y hy
    exact ⟨hstrict y hy,transformed_smooth hg heq (htgt hy)
      (hreg y (htgt hy)).1 (hstrict y hy)⟩
  intro x
  obtain ⟨hx,_,hrec,hbd⟩ := hU x
  refine ⟨hx,mem_closedBall.mpr ((hbd _).trans ?_),hrec,hbd⟩
  rw [← div_mul_eq_mul_div]
  exact (hscale b hb (by linarith) h₂).2

end Glass.ForwardGrid
