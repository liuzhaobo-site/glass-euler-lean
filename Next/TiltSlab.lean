import Next.TiltFan

/-! §6.2. Two ordered physical times at one material position. The
lower time may lie on the shock and the upper one on the truncation. -/
open Set Filter
open scoped Topology
namespace Glass.Tilt

def slab (a b t T d r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ≤ b ∧ t-d*(p.1-a) ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ T-r*(p.1-a)}

variable {a b t T d r : ℝ}

theorem slab_compact (a b t T : ℝ) (hr : 0 < r) (hd : r < d) :
    IsCompact (slab a b t T d r) := by
  let l := (T-t)/(d-r)
  let I := Icc (t-d*(b-a)) (T+r*l)
  apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
    IsCompact (Icc (a-l) b ×ˢ I ×ˢ I)).of_isClosed_subset
  · have h₁ : IsClosed {p : ℝ × ℝ × ℝ | p.1 ≤ b} :=
      isClosed_le continuous_fst continuous_const
    have h₂ : IsClosed {p : ℝ × ℝ × ℝ | t-d*(p.1-a) ≤ p.2.1} :=
      isClosed_le (show Continuous (fun p : ℝ × ℝ × ℝ => t-d*(p.1-a)) by fun_prop)
        continuous_snd.fst
    have h₃ : IsClosed {p : ℝ × ℝ × ℝ | p.2.1 ≤ p.2.2} :=
      isClosed_le continuous_snd.fst continuous_snd.snd
    have h₄ : IsClosed {p : ℝ × ℝ × ℝ | p.2.2 ≤ T-r*(p.1-a)} :=
      isClosed_le continuous_snd.snd
        (show Continuous (fun p : ℝ × ℝ × ℝ => T-r*(p.1-a)) by fun_prop)
    exact h₁.inter (h₂.inter (h₃.inter h₄))
  · rintro p ⟨hx,hs,hu,hv⟩
    have hl : a-p.1 ≤ l :=
      (le_div_iff₀ (sub_pos.mpr hd)).mpr (by linarith only [hs,hu,hv])
    have hlow : t-d*(b-a) ≤ p.2.1 :=
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hx a) (hr.trans hd).le) t).trans hs
    have hhigh : p.2.2 ≤ T+r*l :=
      by linarith only [hv,mul_le_mul_of_nonneg_left hl hr.le]
    exact ⟨⟨by linarith only [hl],hx⟩,⟨hlow,hu.trans hhigh⟩,hlow.trans hu,hhigh⟩

theorem slab_back {p : ℝ × ℝ × ℝ} (hp : p ∈ slab a b t T d r)
    (h₀ : t-d*(p.1-a) < p.2.1) (h₁ : p.2.1 < p.2.2)
    {u v : ℝ} (hv : |v| < r) :
    ∀ᶠ y in 𝓝[<] p.1, (y,p.2.1+u*(y-p.1),p.2.2+v*(y-p.1)) ∈ slab a b t T d r := by
  have hc : Continuous (fun y : ℝ => t-d*(y-a)) := by fun_prop
  have hu : Continuous (fun y : ℝ => p.2.1+u*(y-p.1)) := by fun_prop
  have hw : Continuous (fun y : ℝ => p.2.2+v*(y-p.1)) := by fun_prop
  have hs : ∀ᶠ y in 𝓝[<] p.1, t-d*(y-a) < p.2.1+u*(y-p.1) :=
    hc.continuousWithinAt.tendsto.eventually_lt hu.continuousWithinAt.tendsto (by simpa using h₀)
  have hg : ∀ᶠ y in 𝓝[<] p.1, p.2.1+u*(y-p.1) < p.2.2+v*(y-p.1) :=
    hu.continuousWithinAt.tendsto.eventually_lt hw.continuousWithinAt.tendsto (by simpa using h₁)
  filter_upwards [hs,hg,self_mem_nhdsWithin] with y hy hz h
  change y < p.1 at h
  refine ⟨h.le.trans hp.1,hy.le,hz.le,?_⟩
  change p.2.2 + v*(y-p.1) ≤ T-r*(y-a)
  linarith only [hp.2.2.2,mul_le_mul_of_nonneg_right (abs_lt.mp hv).1.le (sub_nonneg.mpr h.le)]

end Glass.Tilt
