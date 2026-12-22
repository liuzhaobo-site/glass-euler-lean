import Next.AcousticRoot
import Next.RiemannCurve
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
open Set Real
namespace Glass

def matchPressure (γ L R q₁ q₂ t : ℝ) :=
  L * wavePsi γ (t-q₁) + R * wavePsi γ (t-q₂)

variable {γ δ m M L R q₁ q₂ y : ℝ}

theorem matchPressure_slope (hg : 1 < γ)
    (hb : ∀ s : ℝ, |s| ≤ δ → 1/2 ≤ deriv (wavePsi γ) s ∧ |wavePsi γ s| ≤ 2*|s|)
    (hm : 0 < m) (hl : m ≤ L) (hr : m ≤ R) (hq : |q₁-q₂| ≤ δ/2) :
    ∀ t ∈ Icc (q₁-δ/2) (q₁+δ/2),
      DifferentiableAt ℝ (matchPressure γ L R q₁ q₂) t ∧
      m ≤ deriv (matchPressure γ L R q₁ q₂) t := by
  intro t ht
  have ha : |t-q₁| ≤ δ/2 := abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hc : |t-q₂| ≤ δ := by
    refine (abs_sub_le _ q₁ _).trans ?_
    linarith only [ha,hq]
  have hδ : δ/2 ≤ δ := by linarith only [hq,abs_nonneg (q₁-q₂)]
  have hψ (q : ℝ) : HasDerivAt (fun x => wavePsi γ (x-q)) (deriv (wavePsi γ) (t-q)) t := by
    have h := ((wavePsi_smooth hg).differentiable (by decide) (t-q)).hasDerivAt
    have h' := h.comp t ((hasDerivAt_id' t).sub_const q)
    rw [mul_one] at h'
    exact h'
  have hd := ((hψ q₁).const_mul L).add ((hψ q₂).const_mul R)
  refine ⟨hd.differentiableAt,le_trans ?_ hd.deriv.ge⟩
  have ht₁ := mul_le_mul hl (hb _ (ha.trans hδ)).1 (by norm_num) (hm.le.trans hl)
  have ht₂ := mul_le_mul hr (hb _ hc).1 (by norm_num) (hm.le.trans hr)
  linarith only [ht₁,ht₂]

theorem matchPressure_root (hg : 1 < γ)
    (hb : ∀ s : ℝ, |s| ≤ δ → 1/2 ≤ deriv (wavePsi γ) s ∧ |wavePsi γ s| ≤ 2*|s|)
    (hm : 0 < m) (hl : m ≤ L) (hr : m ≤ R) (hu : R ≤ M)
    (hq : |q₁-q₂| ≤ δ/2) (hy : |y|+2*M*|q₁-q₂| ≤ m*(δ/2)) :
    ∃ Q : ℝ, |Q-q₁| ≤ δ/2 ∧ |Q-q₂| ≤ δ ∧
      matchPressure γ L R q₁ q₂ Q = y ∧
      m*(|Q-q₁|+|Q-q₂|) ≤ 2*|y|+(4*M+m)*|q₁-q₂| ∧
      ∀ w : ℝ, |w-q₁| ≤ δ/2 → matchPressure γ L R q₁ q₂ w = y → w = Q := by
  let F := matchPressure γ L R q₁ q₂
  have hp := (abs_nonneg _).trans hq
  have hd := matchPressure_slope hg hb hm hl hr hq
  have hc : ContinuousOn F (Icc (q₁-δ/2) (q₁+δ/2)) :=
    fun t ht => (hd t ht).1.continuousAt.continuousWithinAt
  have he : |y - F q₁| ≤ |y|+2*M*|q₁-q₂| := by
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [show F q₁ = R*wavePsi γ (q₁-q₂) by
          simp only [F,matchPressure,sub_self,wavePsi_zero hg,mul_zero,zero_add],
        abs_mul,abs_of_nonneg (hm.le.trans hr)]
    have h := mul_le_mul hu (hb _ (hq.trans (by linarith only [hp]))).2
      (abs_nonneg _) (hm.le.trans (hr.trans hu))
    exact h.trans_eq (by ring)
  obtain ⟨Q,hQ,heq,hs,hun⟩ := acoustic_root hm hp hc hd (he.trans hy)
  have h₁ : |Q-q₁| ≤ δ/2 := abs_le.mpr ⟨by linarith only [hQ.1],by linarith only [hQ.2]⟩
  have h₂ := abs_sub_le Q q₁ q₂
  refine ⟨Q,h₁,by linarith only [h₁,h₂,hq],heq,?_,?_⟩
  · linarith only [hs,he,mul_le_mul_of_nonneg_left h₂ hm.le]
  · intro w hw
    exact hun w ⟨by linarith only [(abs_le.mp hw).1],by linarith only [(abs_le.mp hw).2]⟩

end Glass

