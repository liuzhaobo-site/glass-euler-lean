import Next.TiltMaximum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

open Filter Set
open scoped Topology
namespace Glass.Tilt

/-- A comparison argument only needs inward *straight* segments from each point. -/
theorem difference_zero {K B : Set Plane} {D : Bool → Plane → ℝ}
    {V : Bool → Plane → ℝ} {L : ℝ}
    (hk : IsCompact K)
    (hc : ∀ i, ∀ p ∈ K, DifferentiableAt ℝ (D i) p)
    (hb : ∀ i, ∀ p ∈ K, p ∈ B → D i p = 0)
    (hin : ∀ i, ∀ p ∈ K, p ∉ B →
      ∀ᶠ t in 𝓝[<] p.1, (t,p.2 + V i p*(t-p.1)) ∈ K)
    (hd : ∀ i, ∀ p ∈ K, p ∉ B → |D (!i) p| ≤ |D i p| →
      |fderiv ℝ (D i) p (1,V i p)| ≤ L*|D i p|) :
    ∀ i, ∀ p ∈ K, D i p = 0 := by
  let W := fun i p => (D i p)^2
  have hW : ∀ i, ContinuousOn (W i) K := fun i p hp =>
    ((hc i p hp).continuousAt.pow 2).continuousWithinAt
  suffices hall : ∀ i, ∀ p ∈ K, W i p ≤ 0 by
    intro i p hp
    exact sq_eq_zero_iff.mp (le_antisymm (hall i p hp) (sq_nonneg _))
  apply two_maximum (B := B) (L := 2*L) hk hW
  · intro i p hp h
    simp [W,hb i p hp h]
  intro i p hp hnb _ hm
  let a := fderiv ℝ (D i) p (1,V i p)
  let τ := fun t => p.2 + V i p*(t-p.1)
  have he : τ p.1 = p.2 := by simp [τ]
  have hτ : HasDerivAt τ (V i p) p.1 := by
    simpa only [mul_one] using (((hasDerivAt_id' p.1).sub_const p.1).const_mul
      (V i p)).const_add p.2
  have hD : HasDerivAt (fun t => D i (t,τ t)) a p.1 :=
    (hc i p hp).hasFDerivAt.comp_hasDerivAt_of_eq (f := fun t => (t,τ t)) p.1
      ((hasDerivAt_id' p.1).prodMk hτ) (by simp only [he])
  refine ⟨a * D i p + D i p * a,⟨τ,he,hin i p hp hnb,?_⟩,?_⟩
  · have h := hD.mul hD
    simp only [he,Prod.mk.eta] at h
    simp only [W,sq]
    exact h.hasDerivWithinAt
  have hle : |D (!i) p| ≤ |D i p| :=
    (sq_le_sq).mp hm
  have hbound := mul_le_mul_of_nonneg_right (hd i p hp hnb hle) (abs_nonneg (D i p))
  have h₀ : a * D i p ≤ L * (D i p)^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,← sq_abs]
    simpa only [mul_assoc,sq] using hbound
  dsimp only [W]
  linarith only [h₀]

end Glass.Tilt

