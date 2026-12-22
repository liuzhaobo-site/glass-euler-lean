import Paper.Sections.SpatialTrial
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! At a switch, the default derivative may be zero. Use a representative
in the correct band at every time, retaining all a.e. identities. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
variable {L : ℕ} {κ ν : Type} {H γ w : ℝ} {H₀ : ℝ → ℝ} {S : Finset κ}
  (a : TrialBand (Fin L) .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)

def bandSpeed (a : TrialBand (Fin L) .a H) (d : TrialBand κ .d H) (_k : TrialBand ν .k H) (t : ℝ) : Labels (Fin L) κ ν → ℝ :=
  Sum.elim (Sum.elim
    (fun l => max (1/2) (min 2 (deriv (a.X l) t)))
    (fun i => max (-2) (min (-1/2) (deriv (d.X i) t)))) (fun _ => 0)

theorem bandSpeed_measurable (i : Labels (Fin L) κ ν) :
    Measurable (fun t => bandSpeed a d k t i) := by
  rcases i with (l|i)|r
  · exact measurable_const.max (measurable_const.min (measurable_deriv _))
  · exact measurable_const.max (measurable_const.min (measurable_deriv _))
  exact measurable_const

theorem bandSpeed_range (t : ℝ) :
    (∀ l, bandSpeed a d k t (la l) ∈ Icc (1/2:ℝ) 2) ∧
    (∀ i, bandSpeed a d k t (ld i) ∈ Icc (-2:ℝ) (-1/2)) ∧
    (∀ r, bandSpeed a d k t (lk r) = 0) := by
  exact ⟨fun l => ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩,
    fun i => ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩,fun _ => rfl⟩

theorem bandSpeed_deriv (i : Labels (Fin L) κ ν) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H),
      HasDerivAt (fun s => bandsCenter a d k s i) (bandSpeed a d k t i) t := by
  rcases i with (l|i)|r
  · filter_upwards [a.speed l] with t ht
    obtain ⟨u,hu,hd⟩ := ht
    change u ∈ Icc (1/2:ℝ) 2 at hu
    change HasDerivAt (a.X l) (max (1/2) (min 2 (deriv (a.X l) t))) t
    rw [hd.deriv,min_eq_right hu.2,max_eq_right hu.1]
    exact hd
  · filter_upwards [d.speed i] with t ht
    obtain ⟨u,hu,hd⟩ := ht
    change u ∈ Icc (-2:ℝ) (-1/2) at hu
    change HasDerivAt (d.X i) (max (-2) (min (-1/2) (deriv (d.X i) t))) t
    rw [hd.deriv,min_eq_right hu.2,max_eq_right hu.1]
    exact hd
  exact spatialSpeed_deriv (a := a) (d := d) (k := k) (lk r)

variable [Fintype κ] [Fintype ν]

theorem bandSpeed_ae : bandSpeed a d k =ᵐ[volume.restrict (Icc 0 H)] spatialSpeed a d k := by
  have h : ∀ᵐ t ∂volume.restrict (Icc 0 H),
      ∀ i, bandSpeed a d k t i = spatialSpeed a d k t i := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [bandSpeed_deriv a d k i,
      spatialSpeed_deriv (a := a) (d := d) (k := k) i] with t hb hs
    exact hb.unique hs
  exact h.mono (fun _ ht => funext ht)

theorem SpatialMean.banded {p : State} {A : ℝ → GasMatrix} {U : Path} {B : ℝ}
    (hm : SpatialMean γ p a d k H₀ w S A U) (hc : IsCutProfile H₀)
    (hr : ∀ t ∈ Icc 0 H, Reconstructed γ (spatialR γ a d k H₀ w S t) (A t) B (U t)) :
    BookMotion a d k γ p U A (bandSpeed a d k) (spatialMass a d H₀ w S)
      (spatialField γ a d H₀ w S) := by
  have h := hm.motion hc hr
  refine ⟨h.physical,?_,h.left,h.right,fun t ht r => ⟨(h.fixed t ht r).1,rfl⟩,
    h.mean,h.start,h.ac,?_,h.spatial⟩
  · intro t _ i
    rcases i with (l|i)|r
    · have hv := (bandSpeed_range a d k t).1 l
      exact abs_le.mpr ⟨(by norm_num : (-2:ℝ) ≤ 1/2).trans hv.1,hv.2⟩
    · have hv := (bandSpeed_range a d k t).2.1 i
      exact abs_le.mpr ⟨hv.1,hv.2.trans (by norm_num)⟩
    · change |(0:ℝ)| ≤ 2
      norm_num
  filter_upwards [bandSpeed_ae a d k,h.evolution] with t he hd
  rw [he]
  exact hd

end Glass
