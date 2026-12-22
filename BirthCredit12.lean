import GridCharge12
import TargetUpper12

/-! At a fixed contact centre the weight is nonincreasing. Accumulating
the absolute *actual* rate with this weight therefore controls the weighted
mass at every time, without assuming an a priori weighted bound. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι κ ν : Type} {H V T γ : ℝ} {L n m N : ℕ}
    {P : ℝ → ℕ → ℝ} {z : ℕ → ℝ} {y : ν → ℝ} {i : SpeedBand}

def constBand (a : TrialBand ι i H) (B : ι → ℝ) (hb : ∀ l, 0 ≤ B l) :
    TrialBand ι i H :=
  {a with m := fun l _ => B l,cont := fun _ => continuousOn_const,pos := fun l _ _ => hb l}

theorem constBand_total [Fintype ι] (a : TrialBand ι i H) (B : ι → ℝ)
    (hb : ∀ l, 0 ≤ B l) (hh : 0 ≤ H) :
    (constBand a B hb).total H = ∑ l, B l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨_,_,h,_⟩ := runningMass_attains ((constBand a B hb).cont l) (right_mem_Icc.mpr hh)
  exact h

theorem factor_time (hm : 0 < m) (z : ℕ → ℝ)
    (hP : ∀ j, 1 ≤ j → j ≤ m → ContinuousOn (fun t => P t j) (Icc 0 H) ∧
      AntitoneOn (fun t => P t j) (Icc 0 H)) (y : ℝ) :
    ContinuousOn (gridFactor hm z P y) (Icc 0 H) ∧ AntitoneOn (gridFactor hm z P y) (Icc 0 H) := by
  have hc : ContinuousOn (fun t => theta hm z (P t) y) (Icc 0 H) := by
    unfold theta Glass.Reverse12.raw
    refine continuousOn_const.inf (continuousOn_const.sup ?_)
    refine ContinuousOn.finset_inf'_apply
      (f := fun j t => candidate z (P t) y (j+1)) _ ?_
    intro j hj
    have hl := (hP (j+1) (by omega) (by have := Finset.mem_range.mp hj; omega)).1
    exact (continuousOn_const.add
      (((continuousOn_const.sub hl).sup continuousOn_const).div_const 8)).sub continuousOn_const
  refine ⟨(hc.pow 8).inv₀ ?_,?_⟩
  · intro t _
    have hn : 0 < theta hm z (P t) y :=
      lt_min (by norm_num) (lt_of_lt_of_le (by positivity) (le_max_left _ _))
    exact (pow_pos hn 8).ne'
  intro s hs t ht hst
  have hv := theta_vertical (x := y) (z := z) (Y := P s) (Y' := P t) (hN := hm)
    (fun j hj hj' => (hP j hj hj').2 hs ht hst)
  have hp : 0 < theta hm z (P s) y :=
    lt_min (by norm_num) (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  unfold gridFactor
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (pow_pos hp 8) (pow_le_pow_left₀ hp.le hv 8)

def credit (H : ℝ) (w r : ℝ → ℝ) := ∫ t in Icc 0 H, w t * |r t|

theorem credit_bound (k : TrialBand ν .k H) {r w : ν → ℝ → ℝ}
    (hb : k.Balances r) (hz : ∀ l, k.m l 0 = 0)
    (hc : ∀ l, ContinuousOn (w l) (Icc 0 H) ∧ AntitoneOn (w l) (Icc 0 H))
    (hw : ∀ l t, 0 ≤ w l t) (l : ν) :
    0 ≤ credit H (w l) (r l) ∧
    IntegrableOn (fun t => w l t * |r l t|) (Icc 0 H) ∧
    ∀ t ∈ Icc 0 H, w l t * k.m l t ≤ credit H (w l) (r l) := by
  have hn (t) := mul_nonneg (hw l t) (abs_nonneg (r l t))
  have hi := IntegrableOn.continuousOn_mul (hc l).1 (hb.1 l).abs isCompact_Icc
  have hn' : 0 ≤ credit H (w l) (r l) := integral_nonneg hn
  refine ⟨hn',hi,?_⟩
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
  rw [hb.2 l t ht,hz,zero_add]
  rcases le_total (∫ s in Icc 0 t, r l s) 0 with h|h
  · rw [max_eq_right h,mul_zero]
    exact hn'
  rw [max_eq_left h,← integral_const_mul]
  refine (integral_mono_ae (((hb.1 l).mono_set hsub).const_mul (w l t))
    (hi.mono_set hsub) ?_).trans (setIntegral_mono_set hi (Eventually.of_forall hn)
      (Eventually.of_forall fun _ h => hsub h))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hw l t)).trans
    (mul_le_mul_of_nonneg_right ((hc l).2 (hsub hs) ht hs.2) (abs_nonneg _))

end Glass.Reverse12.Weighted
