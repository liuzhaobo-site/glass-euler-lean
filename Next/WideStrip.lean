import Next.GapAutomatic
import Next.BehindReduction

open Real Set
namespace Glass.ForwardGrid

variable {γ b d r : ℝ}

theorem speed_window (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1/4) :
    0 < (1-b/64)/chi γ b ∧ (1-b/32)/chi γ b < (1-b/64)/chi γ b ∧
      (1-b/64)/chi γ b < 1/chi γ b := by
  have h := chi_pos hg b
  exact ⟨div_pos (by linarith) h,div_lt_div_of_pos_right (by linarith) h,
    div_lt_div_of_pos_right (by linarith) h⟩

theorem covers_behind (hrd : r < d) {x y : ℝ} (hx : x ∈ Icc (1-4/(d-r)) (1:ℝ))
    (hy : y ∈ Icc (4+d*(1-x)) (8+d*(1-x))) :
    (x,y) ∈ Tilt.strip 1 1 4 12 d r := by
  have h : (1-x)*(d-r) ≤ 4 :=
    (le_div_iff₀ (sub_pos.mpr hrd)).mp (by linarith only [hx.1])
  refine ⟨hx.2,?_,?_⟩ <;> dsimp only
  · linarith only [hy.1]
  · linarith only [hy.2,h]

theorem behind_from_data (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ {n j : ℕ} {b c D : ℝ}
      {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2 * (R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    let d := 1/chi γ b
    let r := (1-b/64)/chi γ b
    ∀ {q v : Tilt.Plane → ℝ},
    (∀ x, (q (4+d*(1-x),x),v (4+d*(1-x),x)) = outgoingPair hg (a.param x)) →
    (∀ p ∈ Tilt.strip 1 1 4 12 d r, Tilt.SmoothAt γ q v (fun x => a.S x-a.z) p) →
    0 < r ∧ r < d ∧ Behind hg a q v d r := by
  obtain ⟨δ,η,hδ,hη,hsp⟩ := speed_from_data hg hC hr
  refine ⟨δ,min η (1/4),hδ,lt_min hη (by norm_num),?_⟩
  intro n j b c D G a h he hn hc hc' hb hb' hu hs d r q v ht hsol
  obtain ⟨hη',hb₁⟩ := le_min_iff.mp hb'
  obtain ⟨hr',hk,hrd⟩ := speed_window hg hb hb₁
  refine ⟨hr',hrd,ht,?_⟩
  intro x hx y hy
  have hp := covers_behind hrd hx hy
  refine ⟨hsol (x,y) hp,lt_trans (hsp h he hn hc hc' hb hη' hu hs hr' hk hrd ?_
    hsol (x,y) hp) hk⟩
  intro z _
  rw [show 4-1/chi γ b*(z-1) = 4+d*(1-z) by unfold d; ring]
  exact ht z

end Glass.ForwardGrid
