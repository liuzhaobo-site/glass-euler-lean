import Paper.Sections.BookMotion
import Paper.Sections.TrialBound

/-! The stationary part of the field consists exactly of the k labels.
This gives the full time estimate with a fixed stationary mass constant. -/
noncomputable section
open MeasureTheory Set
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H V J γ : ℝ} {p : State}

section
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
    {R : ℝ → Labels ι κ ν → GasMatrix}

theorem BookMotion.stationary_sum (hm : BookMotion a d k γ p U A v m R)
    (hg : 1 < γ) {t : ℝ} (ht : t ∈ Icc 0 H) :
    (∑ n, if R t n = gasGenerator γ 0 (-1) 0 then ∫ x, bandsQ a d k t n x else 0) =
      ∑ r, ∫ x, bandsQ a d k t (lk r) x := by
  have hk : columnQ γ (gasGenerator γ 0 (-1) 0) = 0 := columnQ_eq hg rfl
  have hd (ε s : ℝ) : columnQ γ (shockField γ ε s) = -ε := columnQ_eq hg rfl
  have h₁ (l : ι) : R t (la l) ≠ gasGenerator γ 0 (-1) 0 := by
    intro e
    have u := congrArg (columnQ γ) e
    rw [(hm.left t ht l).2,hd,hk] at u
    norm_num at u
  have h₂ (i : κ) : R t (ld i) ≠ gasGenerator γ 0 (-1) 0 := by
    intro e
    have u := congrArg (columnQ γ) e
    rw [(hm.right t ht i).2,hd,hk] at u
    norm_num at u
  have h₃ (r : ν) := (hm.fixed t ht r).1
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  unfold la at h₁
  unfold ld at h₂
  unfold lk at h₃ ⊢
  simp [h₁,h₂,h₃]

theorem BookMotion.finalSystem (hm : BookMotion a d k γ p U A v m R)
    (hg : 1 < γ) (hH : 0 ≤ H) (hb : bandsMass a d k H ≤ 2*V)
    (hk : k.total H ≤ J*V^3) : TrialSystem γ H V J p U A (bandsQ a d k) v R := by
  apply hm.system (right_mem_Icc.mpr hH) hb
  intro t ht
  rw [hm.stationary_sum hg ht]
  exact (bandsQ_k a d k ht).trans hk

end

/-- The smallness threshold and constants are uniform in all three label sets. -/
theorem bookBound (hg : 1 < γ) (hp : Physical γ p) (hH : 0 ≤ H) (J : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ V ∈ Icc (0:ℝ) δ,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
      {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
      {R : ℝ → Labels ι κ ν → GasMatrix},
      BookMotion a d k γ p U A v m R → bandsMass a d k H ≤ 2*V → k.total H ≤ J*V^3 →
      ∀ t ∈ Icc 0 H, (∀ x, |entropy γ (U t x)-entropy γ p| ≤ C*V^3) ∧
        ∀ L : ℝ, Near L p (C*V) (U t) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := trialBound (J := J) hg hp hH
  refine ⟨δ,C,hδ,hC,?_⟩
  intro V hv ι κ ν _ _ _ a d k U A v m R hm hb hk t ht
  have hu := h V hv (hm.finalSystem hg hH hb hk) t ht
  exact ⟨hu.1,hu.2.2⟩

end Glass
