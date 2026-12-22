import Paper.External.Harfe.brouwer
import Paper.Sections.Match

/-! §6.1. The finite dimensional product includes the strength ball and all
auxiliary trial parameters, with continuity required only on that product. -/
noncomputable section
open Set Real Metric
namespace Glass

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem brouwer {K : Set V} (hc : IsCompact K) (hv : Convex ℝ K) (hn : K.Nonempty)
    (f : K → K) (hf : Continuous f) : ∃ x, f x = x :=
  brouwer_fixed_point K hv hc hn ⟨f,hf⟩

def trialDomain (n : ℕ) (r : ℝ) (K : Set V) : Set (Strengths n × V) :=
  closedBall (0 : Strengths n) r ×ˢ K

variable {n j : ℕ} {K : Set V} {r γ b : ℝ}

theorem joint_fixed (hc : IsCompact K) (hv : Convex ℝ K) (hn : K.Nonempty)
    (hr : 0 < r) (star out : trialDomain n r K → CellMeans n)
    (update : trialDomain n r K → V)
    (hs : Continuous star) (ho : Continuous out)
    (hf : Continuous update) (hm : ∀ x, update x ∈ K)
    (γ b : ℝ) (j : ℕ) :
    ∃ x : trialDomain n r K, update x = x.val.2 ∧
      x.val.1 = radial r (beforeProjection γ b j x.val.1 (star x) (out x)) := by
  obtain ⟨hfin,h₁,h₂,h₃⟩ := matching_ball n hr
  letI : FiniteDimensional ℝ (Strengths n) := hfin
  let F : trialDomain n r K → trialDomain n r K := fun x =>
    ⟨(radial r (beforeProjection γ b j x.val.1 (star x) (out x)), update x),
      radial_mem hr _, hm x⟩
  have hcont : Continuous F := by
    apply Continuous.subtype_mk
    exact (match_continuous (γ := γ) (b := b) (j := j) hr
      (continuous_fst.comp continuous_subtype_val) hs ho).prodMk hf
  obtain ⟨x,hx⟩ := brouwer (h₂.prod hc) (h₃.prod hv) (h₁.prod hn) F hcont
  exact ⟨x,congrArg (fun y : trialDomain n r K => y.val.2) hx,
    congrArg (fun y : trialDomain n r K => y.val.1) hx.symm⟩

theorem joint_match (hc : IsCompact K) (hv : Convex ℝ K) (hn : K.Nonempty)
    {c C D : ℝ} (hg : 1 < γ) (hj : 0 < j) (hb : 0 < b)
    (hbc : b ≤ c) (hsmall : c ≤ 1/2)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hcut : C * (3+D) * √c < shockCoeff γ / 4)
    (star out : trialDomain n (√c*b) K → CellMeans n)
    (update : trialDomain n (√c*b) K → V)
    (hs : Continuous star) (ho : Continuous out)
    (hf : Continuous update) (hm : ∀ x, update x ∈ K)
    (he : ∀ x, update x = x.val.2 →
      ∃ (pulses : Fin j → Strengths n) (W : ℝ), W ≤ D * j * b^3 ∧
        (∀ i, ‖pulses i - deriv (jump γ) b • x.val.1‖ ≤ C * c * b^3) ∧
        ‖(adjacent (out x) - adjacent (star x)) - ∑ i, pulses i‖ ≤
          C * (c*j*b^3 + b^6 + b^2*W)) :
    ∃ x, update x = x.val.2 ∧ adjacent (star x) = adjacent (out x) ∧
      ∃ z : ℝ, ∀ i, star x i = out x i + z := by
  have hr := mul_pos (Real.sqrt_pos.mpr (hb.trans_le hbc)) hb
  obtain ⟨x,hx,heq⟩ := joint_fixed hc hv hn hr star out update hs ho hf hm γ b j
  obtain ⟨w,W,hw,hp,hrest⟩ := he x hx
  exact ⟨x,hx,match_of_errors hg hj hb hbc hsmall hC hD hcut hw hp hrest heq⟩

end Glass
