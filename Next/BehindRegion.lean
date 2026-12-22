import Next.StripPropagation

open Set Real
namespace Glass.ForwardGrid

variable {γ b c d r R : ℝ} {n : ℕ} {G : ForwardGrid n c b} {a : G.Input}
    {q v : Tilt.Plane → ℝ}

theorem Behind.tail_region {hg : 1 < γ} (he : Behind hg a q v d r) (h : G.Ready R a)
    (hr : 0 < r) (hrd : r < d) (hd : d ≤ 1) :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (4+d*(1+1/4)+x+1/4) 8,
      (q (t,x),v (t,x)) = outgoingPair hg (a.param (-1/4)) := by
  let U := outgoingPair hg (a.param (-1/4))
  have ht : Antitone (fun z => a.S z-a.z) := fun _ _ hxy =>
    sub_le_sub (h.2.2.1 hxy) le_rfl
  have hleft (x : ℝ) (hx : x ≤ -1/4) :
      q (4+d*(1-x),x) = U.1 ∧ v (4+d*(1-x),x) = U.2 := by
    have hh := (he.1 x).trans (h.left_pair hg hx)
    exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  have hc := Tilt.finite_terminal hg hr hrd hd ht (fun x hx u hu =>
    ⟨(he.2 x hx u hu).1.1,(he.2 x hx u hu).2⟩) hleft
  intro x hx t htx
  obtain ⟨hq,hv⟩ := hc x hx t htx
  exact Prod.ext hq hv

theorem Behind.region {hg : 1 < γ} (he : Behind hg a q v d r) (h : G.Ready R a)
    (hr : 0 < r) (hrd : r < d)
    (hs : ∀ x, |deriv (fun y => exp (outgoingPair hg (a.param y)).1) x| /
      acousticC γ (outgoingPair hg (a.param x)).1 (a.S x - a.z) ≤
      deriv (fun y => (outgoingPair hg (a.param y)).2) x)
    (p : Tilt.Plane) (hp : p ∈ Tilt.strip 1 1 4 8 d r) :
    let S := fun y => a.S y-a.z
    let W := fun i x t => deriv (fun y => Tilt.Z γ q v S i (x,y)) t
    Tilt.sound γ q S p * |deriv (fun y => v (p.2,y)) p.1| ≤
      deriv (fun y => exp (q (p.2,y))) p.1 ∧
    ∀ m : ℝ, m ≤ 0 →
      (∀ i, ∀ x ≤ 1, 4-d*(x-1) ≤ 8-r*(x-1) → m ≤ W i x (4-d*(x-1))) →
      ∀ i, W i p.1 p.2 ∈ Icc m 0 ∧
        beta γ * deriv S p.1 + (1-alpha γ) * W i p.1 p.2 / exp (q (p.2,p.1)) ≤ 0 := by
  intro S W
  have ha : Antitone S := fun _ _ hxy => sub_le_sub (h.2.2.1 hxy) le_rfl
  have hsign (x : ℝ) :
      |deriv (fun y => exp (q (4-d*(y-1),y))) x| / Tilt.sound γ q S (x,4-d*(x-1))
        ≤ deriv (fun y => v (4-d*(y-1),y)) x := by
    have hq (z : ℝ) : q (4-d*(z-1),z) = (outgoingPair hg (a.param z)).1 := by
      rw [show 4-d*(z-1) = 4+d*(1-z) by ring]
      exact congrArg Prod.fst (he.1 z)
    have hv (z : ℝ) : v (4-d*(z-1),z) = (outgoingPair hg (a.param z)).2 := by
      rw [show 4-d*(z-1) = 4+d*(1-z) by ring]
      exact congrArg Prod.snd (he.1 z)
    simpa only [Tilt.sound,S,hq,hv] using hs x
  refine ⟨Tilt.pressure_sign hg hr hrd ha (he.strip hrd) (fun x _ _ => hsign x) hp.1 hp.2,?_⟩
  intro m hm hlow i
  have hI : W i p.1 p.2 ∈ Icc m 0 := by
    refine Tilt.direct_interval hg hr hrd hm ha (he.strip hrd) ?_ i p.1 hp.1 p.2 hp.2
    intro j x hx hl
    have h₁ := he.strip hrd x hx _ (left_mem_Icc.mpr hl)
    exact ⟨hlow j x hx hl,Tilt.initial_sign hg (hr.trans hrd) h₁.1.1
      (h₁.2.trans hrd) (hsign x) j⟩
  exact ⟨hI,add_nonpos (mul_nonpos_of_nonneg_of_nonpos (beta_pos hg).le ha.deriv_nonpos)
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by linarith [(alpha_bounds hg).2]) hI.2) (exp_pos _).le)⟩

end Glass.ForwardGrid

