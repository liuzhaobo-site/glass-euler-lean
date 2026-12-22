import Next.TraceUniform
import Next.TraceVariation
import Next.InvariantLocal
import Next.TiltBootstrap

noncomputable section
open Real Set Metric
open scoped NNReal
namespace Glass.ForwardGrid

variable {n : ℕ} {b c γ R C D : ℝ} {G : ForwardGrid n c b}

def Input.param (a : G.Input) (x : ℝ) : ShockParam :=
  (b,middleInterp (G.u a.x) x,a.S x - a.z)

theorem initial_rectangle (hg : 1 < γ) (M C R : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ L m : ℝ, 0 < L ∧ 0 < m ∧ ∀ {n j : ℕ} {b c D : ℝ}
      {G : ForwardGrid n c b} {a : G.Input},
      G.Ready R a → G.Estimates γ C D j → 0 < c → c ≤ 1 → 0 < b → b ≤ 1 →
      (∀ x, ‖a.param x‖ ≤ M) →
      ∀ x y : ℝ,
                   let U := outgoingPair hg (a.param x)
                   let V := outgoingPair hg (a.param y)
                   let S := a.S x - a.z
                   m ≤ zGap γ V.1 S ∧
                   ∀ i, |zInvariant γ (Tilt.orientation i) U.1 U.2 S -
                     zInvariant γ (Tilt.orientation i) V.1 V.2 S| ≤ L*b^6 := by
  obtain ⟨K,hK⟩ := outgoing_lip hg M
  let B : ℝ := max M (K * |M| + ‖outgoingPair hg 0‖)
  obtain ⟨J,hJ⟩ := Tilt.invariant_lip hg B
  obtain ⟨m,hm,hgap⟩ := Tilt.gap_floor hg B
  refine ⟨1+(J:ℝ)*K*(C+R),m,by positivity,hm,?_⟩
  intro n j b c D G a h he hc hc' hb hb' hM x y U V S
  have hmem (z : ℝ) : a.param z ∈ closedBall (0 : ShockParam) M :=
    mem_closedBall_zero_iff.mpr (hM z)
  have hn (z : ℝ) : ‖outgoingPair hg (a.param z)‖ ≤ B := by
    have h0 : (0 : ShockParam) ∈ closedBall (0 : ShockParam) M :=
      mem_closedBall_self ((norm_nonneg _).trans (hM z))
    have hl := hK.dist_le_mul _ (hmem z) _ h0
    rw [dist_zero_right,dist_eq_norm_sub] at hl
    apply le_trans _ (le_max_right _ _)
    exact (norm_le_norm_sub_add _ _).trans (add_le_add
      (hl.trans (mul_le_mul_of_nonneg_left ((hM z).trans (le_abs_self M)) K.coe_nonneg)) le_rfl)
  have hs : |S| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le (a.param x).2).trans ((norm_snd_le (a.param x)).trans
      ((hM x).trans (le_max_left _ _)))
  refine ⟨hgap V.1 S ?_ hs,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (norm_fst_le V).trans (hn y)
  · intro i
    have hd : dist (a.param x) (a.param y) ≤ (C+R)*b^6 :=
      h.oscillation he hr hc hc' hb hb' hC x y
    refine (hJ i U V S (hn x) (hn y) hs).trans ?_
    calc
      _ ≤ J * (K * ((C+R)*b^6)) := mul_le_mul_of_nonneg_left
        ((hK.dist_le_mul _ (hmem x) _ (hmem y)).trans
          (mul_le_mul_of_nonneg_left hd K.coe_nonneg)) J.coe_nonneg
      _ ≤ _ := by linarith only [show 0 ≤ b^6 by positivity]

end Glass.ForwardGrid
