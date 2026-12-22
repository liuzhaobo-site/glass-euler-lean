import Next.Behind

open Real Set
namespace Glass.ForwardGrid

variable {γ b c d r R : ℝ} {n : ℕ} {G : ForwardGrid n c b} {a : G.Input}
    {q v : Tilt.Plane → ℝ}

theorem Behind.strip {hg : 1 < γ} (he : Behind hg a q v d r) (hrd : r < d) :
    ∀ x ≤ (1:ℝ), ∀ y ∈ Icc (4-d*(x-1)) (8-r*(x-1)),
      Tilt.SmoothAt γ q v (fun w => a.S w-a.z) (x,y) ∧
        1 / Tilt.sound γ q (fun w => a.S w-a.z) (x,y) < r := by
  intro x hx y hy
  have hl : 1-x ≤ 4/(d-r) :=
    (le_div_iff₀ (sub_pos.mpr hrd)).mpr (by linarith only [hy.1,hy.2])
  exact he.2 x ⟨by linarith only [hl],hx⟩ y ⟨by linarith only [hy.1],
    by linarith only [hy.2,mul_le_mul_of_nonneg_right hrd.le (sub_nonneg.mpr hx)]⟩

theorem Behind.variation {hg : 1 < γ} (he : Behind hg a q v d r) (h : G.Ready R a)
    (hr : 0 < r) (hrd : r < d) (hd : d ≤ 1)
    (hs : ∀ x, |deriv (fun y => exp (outgoingPair hg (a.param y)).1) x| /
      acousticC γ (outgoingPair hg (a.param x)).1 (a.S x - a.z) ≤
      deriv (fun y => (outgoingPair hg (a.param y)).2) x)
    {l k u : ℝ} (hl : l ≤ k) (hk : k ≤ 1) (hu : 4+d*(1-l) ≤ u) (hu' : u ≤ 8) :
    let P := fun x => exp (q (u,x))
    MonotoneOn P (Icc l k) ∧
      eVariationOn (fun x => v (u,x)) (Icc l k) ≤ ENNReal.ofReal (P k-P l) ∧
      eVariationOn P (Icc l k) ≤ ENNReal.ofReal (P k-P l) := by
  have ha : Antitone (fun y => a.S y-a.z) := fun _ _ hxy =>
    sub_le_sub (h.2.2.1 hxy) le_rfl
  refine Tilt.spatial_variation hg hr hrd ha (he.strip hrd) ?_ (hrd.le.trans hd) hl hk ?_
  · intro x _ _
    have hq (z : ℝ) : q (4-d*(z-1),z) = (outgoingPair hg (a.param z)).1 := by
      rw [show 4-d*(z-1) = 4+d*(1-z) by ring]
      exact congrArg Prod.fst (he.1 z)
    have hv (z : ℝ) : v (4-d*(z-1),z) = (outgoingPair hg (a.param z)).2 := by
      rw [show 4-d*(z-1) = 4+d*(1-z) by ring]
      exact congrArg Prod.snd (he.1 z)
    simpa only [Tilt.sound,hq,hv] using hs x
  · intro x hx
    refine ⟨?_,?_⟩
    · linarith only [hu,mul_le_mul_of_nonneg_left hx.1 (hr.trans hrd).le]
    · linarith only [hu',mul_le_mul_of_nonneg_left (hx.2.trans hk) hr.le]

end Glass.ForwardGrid
