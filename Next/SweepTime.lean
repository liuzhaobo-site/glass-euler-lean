import Paper.Defs.Euler
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The common and swept parts of a slice at the last moving shock. -/
noncomputable section
open Set MeasureTheory
namespace Glass

def sweepIn (d u : ℝ) : Set ℝ := Ioo 0 1 ∩ {x | u < 4+d*(1-x)}
def sweepOut (d u : ℝ) : Set ℝ := Ioo 0 1 ∩ {x | 4+d*(1-x) ≤ u}

def sweepPath (d : ℝ) (f g : Path) : Path :=
  fun u x => if 4+d*(1-x) ≤ u then g u x else f u x

structure SweepSlice (d : ℝ) (f g : Path) (p : State) (M u : ℝ) : Prop where
  in_meas : AEStronglyMeasurable (f u) (volume.restrict (sweepIn d u))
  out_meas : AEStronglyMeasurable (g u) (volume.restrict (sweepOut d u))
  in_bound : ∀ x ∈ sweepIn d u, ‖f u x - p‖ ≤ M
  out_bound : ∀ x ∈ sweepOut d u, ‖g u x - p‖ ≤ M

variable {d s t u M A B : ℝ} {f g : Path} {p : State}

theorem sweepIn_meas (d u : ℝ) : MeasurableSet (sweepIn d u) :=
  measurableSet_Ioo.inter (isOpen_lt continuous_const (by fun_prop)).measurableSet

theorem sweepOut_meas (d u : ℝ) : MeasurableSet (sweepOut d u) :=
  measurableSet_Ioo.inter (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem sweep_cover (d u : ℝ) : sweepIn d u ∪ sweepOut d u = Ioo 0 1 := by
  refine Subset.antisymm (union_subset inter_subset_left inter_subset_left) ?_
  intro x hx
  exact (lt_or_ge u (4+d*(1-x))).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)

private theorem sweep_finite {I : Set ℝ} (h : I ⊆ Ioo 0 1) :
    volume I < ⊤ := (measure_mono h).trans_lt (by simp)

theorem SweepSlice.bound (h : SweepSlice d f g p M u) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    ‖sweepPath d f g u x - p‖ ≤ M := by
  unfold sweepPath
  split
  · next he => exact h.out_bound x ⟨hx,he⟩
  · next he => exact h.in_bound x ⟨hx,lt_of_not_ge he⟩

theorem SweepSlice.integrable (h : SweepSlice d f g p M u) :
    Integrable (sweepPath d f g u) (dx 1) := by
  have hi {I : Set ℝ} {F : Profile} (hi : I ⊆ Ioo 0 1) (hm : MeasurableSet I)
      (hf : AEStronglyMeasurable F (volume.restrict I)) (hb : ∀ x ∈ I, ‖F x - p‖ ≤ M) :
      IntegrableOn F I := by
    refine IntegrableOn.of_bound (sweep_finite hi) hf (M+‖p‖)
      (ae_restrict_of_forall_mem hm ?_)
    intro x hx
    exact (norm_le_norm_sub_add (F x) p).trans (add_le_add (hb x hx) le_rfl)
  change IntegrableOn (sweepPath d f g u) (Ioo 0 1)
  rw [← sweep_cover d u]
  apply IntegrableOn.union
  · refine (hi inter_subset_left (sweepIn_meas d u) h.in_meas h.in_bound).congr_fun
      (fun x hx => ?_) (sweepIn_meas d u)
    rw [sweepPath,ite_eq_right (show u < 4+d*(1-x) from hx.2).not_ge]
  · refine (hi inter_subset_left (sweepOut_meas d u) h.out_meas h.out_bound).congr_fun
      (fun x hx => ?_) (sweepOut_meas d u)
    rw [sweepPath,ite_eq_left (show 4+d*(1-x) ≤ u from hx.2)]

theorem sweep_measure (hd : 0 < d) (hst : s ≤ t) :
    volume.real (sweepIn d s ∩ sweepOut d t) ≤ (t-s)/d := by
  let a := 1-(t-4)/d
  let b := 1-(s-4)/d
  have hab : a ≤ b := by
    have h := div_le_div_of_nonneg_right (show s-4 ≤ t-4 by linarith only [hst]) hd.le
    unfold a b
    linarith only [h]
  have sub : sweepIn d s ∩ sweepOut d t ⊆ Icc a b := by
    rintro x ⟨⟨_,hx⟩,⟨_,hy⟩⟩
    change s < 4+d*(1-x) at hx
    change 4+d*(1-x) ≤ t at hy
    have ht : 1-x ≤ (t-4)/d := (le_div_iff₀ hd).mpr (by linarith only [hy])
    have hs : (s-4)/d ≤ 1-x := (div_le_iff₀ hd).mpr (by linarith only [hx])
    unfold a b
    constructor <;> linarith only [ht,hs]
  refine (measureReal_mono sub isCompact_Icc.measure_lt_top.ne).trans_eq ?_
  rw [Real.volume_real_Icc_of_le hab]
  unfold a b
  ring

theorem sweep_time (hd : 0 < d) (hst : s ≤ t) (hM : 0 ≤ M)
    (hs : SweepSlice d f g p M s) (ht : SweepSlice d f g p M t)
    (ha : (∫ x in sweepIn d t, ‖f t x - f s x‖) ≤ A*(t-s))
    (hb : (∫ x in sweepOut d s, ‖g t x - g s x‖) ≤ B*(t-s)) :
    l1 1 (sweepPath d f g t) (sweepPath d f g s) ≤ (A+B+2*M/d)*(t-s) := by
  let H := fun x => ‖sweepPath d f g t x - sweepPath d f g s x‖
  let U := sweepIn d t
  let V := sweepOut d s
  let W := sweepIn d s ∩ sweepOut d t
  have hI : IntegrableOn H (Ioo 0 1) := (ht.integrable.sub hs.integrable).norm
  have hU : U ⊆ Ioo 0 1 := inter_subset_left
  have hV : V ⊆ Ioo 0 1 := inter_subset_left
  have hW : W ⊆ Ioo 0 1 := fun _ hx => hx.1.1
  have hm : MeasurableSet W := (sweepIn_meas d s).inter (sweepOut_meas d t)
  have ha' : (∫ x in U, H x) ≤ A*(t-s) := by
    refine le_trans (le_of_eq (setIntegral_congr_fun (sweepIn_meas d t) ?_)) ha
    intro x hx
    have he : t < 4+d*(1-x) := hx.2
    simp only [H,sweepPath,ite_eq_right he.not_ge,ite_eq_right (hst.trans_lt he).not_ge]
  have hb' : (∫ x in V, H x) ≤ B*(t-s) := by
    refine le_trans (le_of_eq (setIntegral_congr_fun (sweepOut_meas d s) ?_)) hb
    intro x hx
    have he : 4+d*(1-x) ≤ s := hx.2
    simp only [H,sweepPath,ite_eq_left he,ite_eq_left (he.trans hst)]
  have hw : (∫ x in W, H x) ≤ (2*M/d)*(t-s) := by
    have he (x) (hx : x ∈ W) : H x ≤ 2*M := by
      rw [two_mul]
      refine (norm_sub_le_norm_sub_add_norm_sub _ p _).trans (add_le_add (ht.bound (hW hx)) ?_)
      rw [norm_sub_rev]
      exact hs.bound (hW hx)
    refine (setIntegral_mono_on (hI.mono_set hW)
      (integrableOn_const (C := 2*M) (sweep_finite hW).ne) hm he).trans ?_
    rw [setIntegral_const,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (sweep_measure hd hst)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hM)).trans_eq (by ring)
  have huv : Disjoint U V := disjoint_left.mpr fun x hx hy =>
    (show t < 4+d*(1-x) from hx.2).not_ge ((show 4+d*(1-x) ≤ s from hy.2).trans hst)
  have huw : Disjoint (U ∪ V) W := by
    refine disjoint_left.mpr ?_
    rintro x (hx|hx) hw'
    · exact (show t < 4+d*(1-x) from hx.2).not_ge hw'.2.2
    · exact (show s < 4+d*(1-x) from hw'.1.2).not_ge hx.2
  have hc : Ioo 0 1 = (U ∪ V) ∪ W := by
    refine Subset.antisymm ?_ (union_subset (union_subset hU hV) hW)
    intro x hx
    rcases le_or_gt (4+d*(1-x)) s with h|h
    · exact Or.inl (Or.inr ⟨hx,h⟩)
    rcases le_or_gt (4+d*(1-x)) t with he|he
    · exact Or.inr ⟨⟨hx,h⟩,⟨hx,he⟩⟩
    · exact Or.inl (Or.inl ⟨hx,he⟩)
  change (∫ x in Ioo 0 1, H x) ≤ _
  rw [hc,setIntegral_union huw hm (hI.mono_set (union_subset hU hV)) (hI.mono_set hW),
    setIntegral_union huv (sweepOut_meas d s) (hI.mono_set hU) (hI.mono_set hV)]
  exact (add_le_add (add_le_add ha' hb') hw).trans_eq (by ring)

end Glass
