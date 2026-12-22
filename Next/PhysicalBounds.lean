import Next.DirectBounds
import Next.LineBound
import Next.WideStrip

open Real Set
namespace Glass.ForwardGrid
variable {γ : ℝ}

/- The derivative constant is selected at fixed resolution, ahead of
the time horizon and ahead of the smooth solution. -/
set_option maxHeartbeats 450000 in
theorem physical_bounds (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ {n j : ℕ} {b c D : ℝ}
      {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 →
    2*c ≤ beta γ/160 → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2*(R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    let d := 1/chi γ b
    let r := (1-b/64)/chi γ b
    let S := fun x => a.S x-a.z
    ∃ B : ℝ, 0 < B ∧ (∀ x, |deriv S x| ≤ B) ∧
    ∀ {T : ℝ} {q v : Tilt.Plane → ℝ},
    (∀ x, (q (4+d*(1-x),x),v (4+d*(1-x),x)) = outgoingPair hg (a.param x)) →
    (∀ p ∈ Tilt.strip 1 1 4 T d r, Tilt.SmoothAt γ q v S p) →
    ∀ p ∈ Tilt.strip 1 1 4 T d r,
    let A := 2*B/(d-r)
    (∀ i, deriv (fun y => Tilt.Z γ q v S i (p.1,y)) p.2 ∈ Icc (-A) 0) ∧
    |deriv (fun y => v (y,p.1)) p.2| ≤ A ∧
    |deriv (fun y => exp (q (y,p.1))) p.2| ≤ A * Tilt.sound γ q S p ∧
    |deriv (fun y => exp (q (p.2,y))) p.1| ≤ A ∧
    |deriv (fun y => v (p.2,y)) p.1| ≤ A / Tilt.sound γ q S p := by
  obtain ⟨δ,η,hδ,hη,hsp⟩ := speed_from_data hg hC hr
  obtain ⟨δ',hδ',hsign⟩ := pair_sign hg
  refine ⟨min δ δ',min η (1/4),lt_min hδ hδ',lt_min hη (by norm_num),?_⟩
  intro n j b c D G a h he hn hc hc' hc₀ hb hb' hu hs d r S
  obtain ⟨hη',hb₁⟩ := le_min_iff.mp hb'
  obtain ⟨hr',hmid,hrd⟩ := speed_window hg hb hb₁
  have hl := mul_le_mul_of_nonneg_right (min_le_left δ δ') hb.le
  have hl' := mul_le_mul_of_nonneg_right (min_le_right δ δ') hb.le
  have hv' := hsign h he hn hr hb hb₁ hc₀ (hu.trans hl') (hs.trans hl')
  obtain ⟨B,hB,hbnd⟩ := h.line_bound hg
  refine ⟨B,hB,fun x => (hbnd x).2,?_⟩
  intro T q v ht hsol p hp
  have ht' (x : ℝ) : (q (4-d*(x-1),x),v (4-d*(x-1),x)) = outgoingPair hg (a.param x) := by
    rw [show 4-d*(x-1) = 4+d*(1-x) by ring]
    exact ht x
  have hspd := hsp (q := q) (v := v) (t := 4) (T := T)
    h he hn hc hc' hb hη' (hu.trans hl) (hs.trans hl) hr' hmid hrd (fun x _ => ht' x) hsol
  have ha : Antitone S := fun _ _ hxy => sub_le_sub (h.2.2.1 hxy) le_rfl
  refine Tilt.direct_bounds (t := 4) (T := T) (q := q) (v := v) (S := S)
    hg hr' hrd hB.le ha (fun x hx y hy =>
      ⟨hsol (x,y) ⟨hx,hy⟩,lt_trans (hspd (x,y) ⟨hx,hy⟩) hmid⟩) ?_ hp.1 hp.2
  intro x _ _
  have hq (z : ℝ) : q (4-d*(z-1),z) = (outgoingPair hg (a.param z)).1 :=
    congrArg Prod.fst (ht' z)
  have hv (z : ℝ) : v (4-d*(z-1),z) = (outgoingPair hg (a.param z)).2 :=
    congrArg Prod.snd (ht' z)
  change |deriv (fun y => exp (q (4-d*(y-1),y))) x| /
      Tilt.sound γ q S (x,4-d*(x-1)) ≤ deriv (fun y => v (4-d*(y-1),y)) x ∧
      deriv (fun y => v (4-d*(y-1),y)) x ≤ B
  simpa only [Tilt.sound,hq,hv,S] using And.intro (hv' x) (hbnd x).1

end Glass.ForwardGrid
