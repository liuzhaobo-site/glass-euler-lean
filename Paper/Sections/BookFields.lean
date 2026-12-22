import Paper.Sections.TrialBootstrap
import Paper.Sections.SystemControl

/-! Assemble the three spatial densities in the label type of the
crossing book. The bound on each slice uses only the running maxima
up to that time, as needed before the bootstrap closes. -/
noncomputable section
open Set MeasureTheory
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H : ℝ}
    (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)

def bandsQ (t : ℝ) (n : Labels ι κ ν) (x : ℝ) :=
  Sum.elim (Sum.elim (a.labelDensity t x) (d.labelDensity t x)) (k.labelDensity t x) n

def bandsMass (t : ℝ) := a.total t + d.total t + k.total t

namespace TrialBand
variable {j : SpeedBand} (F : TrialBand ι j H)

omit [Fintype ι] in
theorem label_spec {t : ℝ} (ht : t ∈ Icc 0 H) (l : ι) :
    Continuous (fun x => F.labelDensity t x l) ∧
      (∀ x, 0 ≤ F.labelDensity t x l) ∧ Integrable (fun x => F.labelDensity t x l) := by
  have hp : (∫ x, F.φ l (x - F.X l t)) = 1 := by
    rw [integral_sub_right_eq_self,F.prob]
  exact ⟨continuous_const.mul ((F.shape l).comp (continuous_id.sub continuous_const)),
    fun x => F.density_pos ht x l,(integrable_of_integral_eq_one hp).const_mul _⟩

omit [Fintype ι] in
theorem label_mass {t : ℝ} (l : ι) :
    (∫ x, F.labelDensity t x l) = F.m l t := by
  unfold labelDensity
  rw [integral_const_mul,integral_sub_right_eq_self,F.prob,mul_one]

theorem label_total {t : ℝ} (ht : t ∈ Icc 0 H) :
    (∑ l, ∫ x, F.labelDensity t x l) ≤ F.total t := by
  refine Finset.sum_le_sum fun l _ => ?_
  rw [F.label_mass]
  exact (F.running ht l).2 t (right_mem_Icc.mpr ht.1)

theorem total_mono : MonotoneOn F.total (Icc 0 H) := by
  intro s hs t ht hst
  exact (F.before ht).before_total (show s ∈ Icc 0 t from ⟨hs.1,hst⟩)

end TrialBand

omit [Fintype ι] [Fintype κ] [Fintype ν] in
theorem bandsQ_spec {t : ℝ} (ht : t ∈ Icc 0 H) (n : Labels ι κ ν) :
    Continuous (bandsQ a d k t n) ∧ (∀ x, 0 ≤ bandsQ a d k t n x) ∧
      Integrable (bandsQ a d k t n) := by
  rcases n with (l|i)|r
  · exact a.label_spec ht l
  · exact d.label_spec ht i
  · exact k.label_spec ht r

theorem bandsQ_mass {t : ℝ} (ht : t ∈ Icc 0 H) :
    (∑ n, ∫ x, bandsQ a d k t n x) ≤ bandsMass a d k t := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  exact add_le_add (add_le_add (a.label_total ht) (d.label_total ht)) (k.label_total ht)

theorem bandsMass_mono : MonotoneOn (bandsMass a d k) (Icc 0 H) := by
  intro s hs t ht hst
  exact add_le_add (add_le_add (a.total_mono hs ht hst) (d.total_mono hs ht hst))
    (k.total_mono hs ht hst)

omit [Fintype ι] [Fintype κ] in
theorem bandsQ_k {t : ℝ} (ht : t ∈ Icc 0 H) :
    (∑ r, ∫ x, bandsQ a d k t (lk r) x) ≤ k.total H :=
  (k.label_total ht).trans (k.before_total ht)

end Glass
