import Next.GasFromLabels
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open Real Set
namespace Glass.Tilt

abbrev Args := ℝ × ℝ × ℝ

def orderedQ (γ : ℝ) (S : ℝ → ℝ) (i : Bool) (p : Args) :=
  if i then gapPressure γ (S p.1) p.2.1 p.2.2
  else gapPressure γ (S p.1) p.2.2 p.2.1

def slopeTime (γ a : ℝ) (S : ℝ → ℝ) (i : Bool) (p : Args) :=
  a + orientation i / acousticC γ (orderedQ γ S i p) (S p.1)

def gasVelocity (γ a : ℝ) (S : ℝ → ℝ) : Velocities := fun i p =>
  let l := 1 / slopeTime γ a S i p
  (l,l * (beta γ * deriv S p.1 / 2 * (p.2.1 - p.2.2)))

def validArgs (γ a : ℝ) (S : ℝ → ℝ) (i : Bool) (p : Args) :=
  (if i then p.2.2 < p.2.1 else p.2.1 < p.2.2) ∧ 0 < slopeTime γ a S i p

variable {γ a b : ℝ} {S : ℝ → ℝ} {p : Plane} {z : Bool → Plane → ℝ}

theorem orderedQ_at (i : Bool) :
    orderedQ γ S i (pointArgs z i (localTilt a b p)) = localQ γ a b S z p := by
  cases i <;> rfl

theorem gasVelocity_reg (hg : 1 < γ) (hs : ContDiff ℝ 2 S)
    (i : Bool) {u : Args} (hu : validArgs γ a S i u) :
    ContDiffAt ℝ 1 (gasVelocity γ a S i) u := by
  have h₀ := zero_lt_one.trans hg
  have ha := (alpha_bounds hg).1
  have hS : ContDiff ℝ 1 S := hs.of_le (by norm_num)
  have hd : ContDiff ℝ 1 (deriv S) := hs.deriv'
  have hq : ContDiffAt ℝ 1 (orderedQ γ S i) u := by
    have hp := hu.1
    unfold orderedQ
    cases i <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      gapPressure] at hp ⊢
    · have hh := sub_pos.mpr hp
      have hn : (u.2.2-u.2.1)/2 * (√γ*alpha γ) ≠ 0 := by positivity
      fun_prop (disch := exact hn)
    · have hh := sub_pos.mpr hp
      have hn : (u.2.1-u.2.2)/2 * (√γ*alpha γ) ≠ 0 := by positivity
      fun_prop (disch := exact hn)
  have hc : ContDiffAt ℝ 1 (fun x : Args => acousticC γ (orderedQ γ S i x) (S x.1)) u := by
    unfold acousticC cOut
    fun_prop
  have hl : ContDiffAt ℝ 1 (slopeTime γ a S i) u :=
    contDiffAt_const.add (contDiffAt_const.div hc (acousticC_pos hg _ _).ne')
  have hi : ContDiffAt ℝ 1 (fun x => 1 / slopeTime γ a S i x) u :=
    contDiffAt_const.div hl hu.2.ne'
  exact hi.prodMk (hi.mul (by fun_prop))

theorem gas_reconstruction (hg : 1 < γ) (hs : ContDiffAt ℝ 1 S p.2)
    (hu : ∀ i, validArgs γ a S i (pointArgs z i (localTilt a b p)))
    (hd : diagonalAt (gasVelocity γ a S) z (localTilt a b p)) :
    ContDiffAt ℝ 1 (localQ γ a b S z) p ∧ ContDiffAt ℝ 1 (localV a b z) p ∧
    AcousticAt γ (localQ γ a b S z) (localV a b z) S (p.2,p.1) := by
  have hz : gapAt z (localTilt a b p) := (hu true).1
  have hc := fun i => (hd i).1
  obtain ⟨hq,hv⟩ := recovered_smooth hg hz hc hs
  refine ⟨hq,hv,acoustic_of_invariants hg (hq.differentiableAt one_ne_zero)
    (hv.differentiableAt one_ne_zero) (hs.differentiableAt one_ne_zero) ?_⟩
  intro i
  apply recovered_RI hg hz hc
  have hn := (hu i).2.ne'
  have he := (hd i).2
  simp only [gasVelocity,slopeTime,orderedQ_at] at hn he
  exact ⟨hn,he⟩

end Glass.Tilt

