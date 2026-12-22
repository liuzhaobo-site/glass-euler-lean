import Next.UniformTime
import Next.SweepTime

open Real Set MeasureTheory
namespace Glass

/-- The common outgoing region is a closed interval up to null endpoints.
The bound also holds before the shock enters the spatial domain. -/
theorem sweepOut_integral {d s D : ℝ} {F : ℝ → ℝ} (hd : 0 < d) (hD : 0 ≤ D)
    (h : ∀ l : ℝ, l ≤ 1 → 4+d*(1-l) ≤ s → (∫ x in Icc l 1, F x) ≤ D) :
    (∫ x in sweepOut d s, F x) ≤ D := by
  let l := max 0 (1-(s-4)/d)
  have he (x : ℝ) : 4+d*(1-x) ≤ s ↔ 1-(s-4)/d ≤ x := by
    rw [sub_le_comm,le_div_iff₀ hd]
    constructor <;> intro hx <;> linarith only [hx]
  have hi : Icc (0:ℝ) 1 ∩ {x | 4+d*(1-x) ≤ s} = Icc l 1 := by
    ext x
    simp only [mem_inter_iff,mem_Icc,mem_ofPred_eq,he,l,max_le_iff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  have hI : sweepOut d s =ᵐ[volume] Icc l 1 := by
    rw [← hi]
    exact ae_eq_set_inter Ioo_ae_eq_Icc .rfl
  rw [setIntegral_congr_set hI]
  by_cases hl : l ≤ 1
  · exact h l hl ((he l).mpr (le_max_right _ _))
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hl),setIntegral_empty]
    exact hD

namespace ForwardGrid

/-- Uniform time estimate after adjoining the moving discontinuity.
Only the incoming estimate and the two endpoint slice bounds are required. -/
theorem sweep_uniform {γ : ℝ} (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η B : ℝ, 0 < δ ∧ 0 < η ∧ 0 < B ∧ ∀ {n j : ℕ} {b c D : ℝ}
      {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 → 2*c ≤ beta γ/160 → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2 * (R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    let d := 1/chi γ b
    let r := (1-b/64)/chi γ b
    ∀ {q v : Tilt.Plane → ℝ},
      (∀ x, (q (4+d*(1-x),x),v (4+d*(1-x),x)) = outgoingPair hg (a.param x)) →
      (∀ p ∈ Tilt.strip 1 1 4 12 d r, Tilt.SmoothAt γ q v (fun x => a.S x-a.z) p ∧
        ContDiffAt ℝ 1 v (p.2,p.1)) →
      ∀ {s t M A : ℝ} {p : State} {f : Path}, s ≤ t → t ≤ 8 → 0 ≤ M →
      SweepSlice d f (a.behind γ q v) p M s → SweepSlice d f (a.behind γ q v) p M t →
      (∫ x in sweepIn d t, ‖f t x - f s x‖) ≤ A*(t-s) →
      l1 1 (sweepPath d f (a.behind γ q v) t) (sweepPath d f (a.behind γ q v) s) ≤
        (A+B*b^6+2*M/d)*(t-s) := by
  obtain ⟨δ,η,B,hδ,hη,hB,H⟩ := uniform_time hg hC hr
  refine ⟨δ,η,B,hδ,hη,hB,?_⟩
  intro n j b c D G a h he hn hc hc' hc₀ hb hb' hu hz d r q v hq hv s t M A p f hst ht hM hs ht' ha
  have hd : 0 < d := one_div_pos.mpr (chi_pos hg b)
  refine sweep_time hd hst hM hs ht' ha ?_
  refine sweepOut_integral hd (mul_nonneg (by positivity) (sub_nonneg.mpr hst)) ?_
  intro l hl h₀
  exact H h he hn hc hc' hc₀ hb hb' hu hz hq hv hl le_rfl h₀ hst ht

end ForwardGrid
end Glass
