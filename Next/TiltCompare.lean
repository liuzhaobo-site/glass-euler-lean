import Next.TiltDirections
import Next.TiltIncrements
import Next.SlabSpeed

open Set
namespace Glass.Tilt
variable {a b t T d r σ m γ : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}

/-- The local C¹ condition on speed is only used to bound its difference
at two times by a finite multiple of the time gap on a compact set. -/
def SmoothAt (γ : ℝ) (q v : Plane → ℝ) (S : ℝ → ℝ) (p : Plane) : Prop :=
  AcousticAt γ q v S p ∧ ContDiffAt ℝ 1 q (p.2,p.1) ∧ ContDiffAt ℝ 1 S p.1

theorem compare_z (hg : 1 < γ) (hr : 0 < r) (hd : r < d) (hm : m ≤ 0)
    (hs : Antitone S)
    (he : ∀ x ≤ b, ∀ u ∈ Icc (t-d*(x-a)) (T-r*(x-a)),
      SmoothAt γ q v S (x,u) ∧ 1 / sound γ q S (x,u) < r)
    (hb : ∀ i, ∀ x ≤ b, ∀ u ∈ Icc (t-d*(x-a)) (T-r*(x-a)), t-d*(x-a) = u →
      σ * (deriv (fun y => Z γ q v S i (x,y)) u - m) ≤ 0) :
    ∀ i, ∀ p ∈ slab a b t T d r, σ * (incr (Z γ q v S i) p - m*(p.2.2-p.2.1)) ≤ 0 := by
  have low (p : Triple) (h : p ∈ slab a b t T d r) :
      p.2.1 ∈ Icc (t-d*(p.1-a)) (T-r*(p.1-a)) := ⟨h.2.1,h.2.2.1.trans h.2.2.2⟩
  have high (p : Triple) (h : p ∈ slab a b t T d r) :
      p.2.2 ∈ Icc (t-d*(p.1-a)) (T-r*(p.1-a)) := ⟨h.2.1.trans h.2.2.1,h.2.2.2⟩
  obtain ⟨L,hL⟩ := slab_speed (a := a) (b := b) (t := t) (T := T) hr hd
    (speed := speed γ q S) (by
      intro i p hp
      obtain ⟨_,hq,hS⟩ := (he p.1 hp.1 p.2.1 (low p hp)).1
      exact regular_speed hg hq hS i)
  refine increments (L := L) hr hd hm ?_ ?_ ?_
  · intro i p hp
    have h₁ := (he p.1 hp.1 p.2.1 (low p hp)).1.1.z_cont hg i
    have h₂ := (he p.1 hp.1 p.2.2 (high p hp)).1.1.z_cont hg i
    exact ((h₂.comp (f := fun z : Triple => (z.1,z.2.2))
      (continuous_fst.prodMk continuous_snd.snd).continuousAt).sub
      (h₁.comp (f := fun z : Triple => (z.1,z.2.1))
      (continuous_fst.prodMk continuous_snd.fst).continuousAt)).continuousWithinAt
  · intro i p hp h
    exact ⟨_,((he _ hp.1 _ (low p hp)).1.1.z_time hg i).hasDerivAt,
      hb i _ hp.1 _ (low p hp) h⟩
  · intro i p hp _ ht
    obtain ⟨B,hB,hb'⟩ := speed_secant hg i (q (p.2.1,p.1)) (v (p.2.1,p.1))
      (q (p.2.2,p.1)) (v (p.2.2,p.1)) (S p.1)
    obtain ⟨hu,hc⟩ := he _ hp.1 _ (high p hp)
    refine ⟨beta γ * deriv S p.1 / 2,B,speed γ q S i (p.1,p.2.1),
      speed γ q S i (p.1,p.2.2),?_,hB,?_,hL i p hp ht,hb',
      (he _ hp.1 _ (low p hp)).1.1.z_along hg i,hu.1.z_along hg i⟩
    · exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (beta_pos hg).le hs.deriv_nonpos) (by norm_num)
    · have ho : |orientation i| = 1 := by cases i <;> simp [orientation]
      have hpos : 0 < sound γ q S (p.1,p.2.2) := acousticC_pos hg _ _
      rwa [speed,abs_div,ho,abs_of_pos hpos]

end Glass.Tilt
