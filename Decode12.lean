import WholeLimit12

/-! Restricting the whole-line L¹ class to a translated interval is
nonexpansive. A representative is recovered by adding the equilibrium. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.Cauchy12
open New12 Initial12 Evolution12

variable {γ z L : ℝ} {U : Profile} {f g : Data}

def decode (γ z : ℝ) (f : Data) : Profile := fun x => f (x+z) + reference γ

theorem decode_int (γ z L : ℝ) (f : Data) : Integrable (decode γ z f) (dx L) := by
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have hi := (measurePreserving_add_right volume z).integrable_comp_of_integrable
    (L1.integrable_coeFn f)
  exact hi.integrableOn.add (integrable_const (reference γ))

theorem decode_eq (h : Integrable (fun x => U x - reference γ)) :
    SliceEq L (decode γ z (data γ U)) (fun x => U (x+z)) := by
  have he := (measurePreserving_add_right volume z).quasiMeasurePreserving.ae (data_ae h)
  filter_upwards [ae_restrict_of_ae he] with x hx
  change data γ U (x+z) = U (x+z) - reference γ at hx
  rw [decode,hx,sub_add_cancel]

theorem decode_dist (γ z L : ℝ) (f g : Data) :
    l1 L (decode γ z f) (decode γ z g) ≤ dist f g := by
  have hi : Integrable (fun x : ℝ => dist (f x) (g x)) := by
    simp only [dist_eq_norm]
    exact ((L1.integrable_coeFn f).sub (L1.integrable_coeFn g)).norm
  rw [L1.dist_eq_integral_dist,← integral_add_right_eq_self (fun x => dist (f x) (g x)) z]
  have h := (measurePreserving_add_right volume z).integrable_comp_of_integrable hi
  have hh := setIntegral_le_integral (s := Ioo (0:ℝ) L) h
    (Eventually.of_forall fun _ => dist_nonneg)
  simpa only [l1,decode,dx,Function.comp_apply,add_sub_add_right_eq_sub,dist_eq_norm] using hh

theorem decode_lim {F : ℕ → Profile}
    (hi : ∀ n, Integrable (fun x => F n x - reference γ))
    (hl : Tendsto (fun n => data γ (F n)) atTop (𝓝 f)) :
    Tendsto (fun n => l1 L (fun x => F n (x+z)) (decode γ z f)) atTop (𝓝 0) := by
  have hd := tendsto_iff_dist_tendsto_zero.mp hl
  refine squeeze_zero (fun _ => l1_nonneg _ _ _) (fun i => ?_) hd
  rw [← l1_of_eq (decode_eq (L := L) (z := z) (hi i))
    (g := decode γ z f) EventuallyEq.rfl]
  exact decode_dist γ z L _ _

end Glass.Cauchy12
