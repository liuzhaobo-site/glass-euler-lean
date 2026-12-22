import GridCharge12
import Tail12

/-! Compare the clipped weight at the bump centre and along a trajectory
up to its assigned passage. Even the coarse acoustic speed bounds suffice. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Classical
namespace Glass.Reverse12

variable {H t s x y w u b σ M E W : ℝ} {m N i : ℕ} {z Y : ℕ → ℝ}
  {P : ℝ → ℕ → ℝ} {X : ℝ → ℝ} {hm : 0 < m}

theorem theta_near (hm : 0 < m) (hw : 0 < w) (hf : w ≤ 1/(m:ℝ))
    (h : |x-y| ≤ 2*w) :
    theta hm z Y x ≤ 4*theta hm z Y y := by
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h₂ : 0 < (m:ℝ) := by positivity
  have ht : w ≤ theta hm z Y y :=
    hf.trans (le_min ((div_le_iff₀ h₂).mpr (by linarith)) (le_max_left _ _))
  have hr : raw hm z Y x - 3*w ≤ raw hm z Y y := by
    refine le_raw fun j hj hj' => ?_
    have ha := raw_le (x := x) (z := z) (Y := Y) hm hj hj'
    have hb : max (x-Y j) 0 ≤ max (y-Y j) 0 + 2*w := max_le
      (by linarith only [(abs_le.mp h).2,le_max_left (y-Y j) 0])
      (by linarith only [hw,le_max_right (y-Y j) 0])
    unfold candidate at *
    linarith only [hw,ha,hb,(abs_le.mp h).1]
  have hv : theta hm z Y x - 3*w ≤ theta hm z Y y := by
    unfold theta
    rw [sub_le_iff_le_add,← min_add_add_right]
    refine min_le_min (le_add_of_nonneg_right (by positivity)) (max_le ?_ ?_)
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
    exact (sub_le_iff_le_add.mp hr).trans (add_le_add (le_max_right _ _) le_rfl)
  linarith only [ht,hv]

theorem theta_until (hm : 0 < m) (hts : t ≤ s)
    (hx : (s-t)/2 ≤ X s-X t)
    (hy : ∀ j, 1 ≤ j → j ≤ m → P t j-P s j ≤ 3*(s-t)/2) :
    theta hm z (P s) (X s) ≤ theta hm z (P t) (X t) := by
  apply theta_mono
  intro j hj hj'
  have ha : max (X s-P s j) 0 ≤ max (X t-P t j) 0 + 8*(X s-X t) := max_le
    (by linarith only [hts,hx,hy j hj hj',le_max_left (X t-P t j) 0])
    (by linarith only [hts,hx,le_max_right (X t-P t j) 0])
  unfold candidate
  linarith only [ha]

theorem Schedule.before_cap (hz : Schedule z) (hm : 0 < m) (hi : 1 ≤ i) (hi' : i ≤ m)
    (hw : 0 < w) (hf : w ≤ 1/(m:ℝ)) (hnear : |X t-y| ≤ 2*w)
    (hts : t ≤ s) (hx : (s-t)/2 ≤ X s-X t)
    (hy : ∀ j, 1 ≤ j → j ≤ m → P t j-P s j ≤ 3*(s-t)/2)
    (hrange : -1/8 ≤ X s) (hpass : P s i = X s)
    (hgap : ∀ j, 1 ≤ j → j ≤ m → z j < z i → 16*(z i-z j) ≤ P s i-P s j)
    (hs : 0 < σ) (hb : 0 < b) (ha : 0 ≤ M) (hw' : 0 ≤ W) (he : 0 ≤ E)
    (h : u ≤ E * targetMass b σ M W (X s) z i) :
    gridFactor hm z P y t * u ≤ cap (σ*b^3) (4^8*E) M W i := by
  have hpath := (theta_until (z := z) hm hts hx hy).trans (theta_near hm hw hf hnear)
  have hcap := hz.target_cap hi hi' hrange hpass hgap hs hb ha hw' he hpath h
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hcap (by norm_num : (0:ℝ) ≤ 4^8)).trans_eq ?_)
  · rw [mul_pow,mul_inv_rev,gridFactor]
    ring
  unfold cap
  ring

end Glass.Reverse12
