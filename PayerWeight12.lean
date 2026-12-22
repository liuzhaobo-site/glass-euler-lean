import GateMiddle12
import Paper.Sections.AcousticMotion
import Update12

/-! The inverse eighth power of the clipped distance is monotone along
an acoustic payer. Its variation on the launch scale is uniformly bounded. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ} {p : State}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap


variable {a b δ : ℝ}





variable {m : ℕ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {hm : 0 < m}

def payerWeight (hm : 0 < m) (z : ℕ → ℝ) (P : ℝ → ℕ → ℝ) (x t : ℝ) :=
  ((theta hm z (P t) x)^8)⁻¹

theorem payer_nonneg (hm : 0 < m) (z : ℕ → ℝ) (P : ℝ → ℕ → ℝ) (x t : ℝ) :
    0 ≤ payerWeight hm z P x t := (theta_weight (Y := P t) hm z x).1

theorem payer_close (hm : 0 < m) (z : ℕ → ℝ) (P : ℝ → ℕ → ℝ) (t : ℝ)
    {u v : ℝ} (hf : √w ≤ 1/(m:ℝ)) (h : |u-v| ≤ 5*√w) :
    payerWeight hm z P u t ≤ 8^8 * payerWeight hm z P v t := by
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h₂ : 0 < (m:ℝ) := by positivity
  have ht : 1/(m:ℝ) ≤ theta hm z (P t) u :=
    le_min ((div_le_iff₀ h₂).mpr (by linarith)) (le_max_left _ _)
  have hr : Glass.Reverse12.raw hm z (P t) v - 6*√w ≤ Glass.Reverse12.raw hm z (P t) u := by
    refine le_raw fun j hj hj' => ?_
    have ha := raw_le (x := v) (z := z) (Y := P t) hm hj hj'
    have hb : max (v-P t j) 0 ≤ max (u-P t j) 0 + 5*√w := max_le
      (by linarith only [(abs_le.mp h).1,le_max_left (u-P t j) 0])
      (by linarith only [sqrt_nonneg w,le_max_right (u-P t j) 0])
    unfold candidate at *
    linarith only [sqrt_nonneg w,ha,hb,(abs_le.mp h).2]
  have hv : theta hm z (P t) v - 6*√w ≤ theta hm z (P t) u := by
    unfold theta
    rw [sub_le_iff_le_add,← min_add_add_right]
    refine min_le_min (le_add_of_nonneg_right (by positivity)) (max_le ?_ ?_)
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
    exact (sub_le_iff_le_add.mp hr).trans (add_le_add (le_max_right _ _) le_rfl)
  have hpos : 0 < theta hm z (P t) v :=
    lt_min (by norm_num) (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  have hpos' : 0 < theta hm z (P t) u := lt_of_lt_of_le (by positivity) ht
  have hθ : theta hm z (P t) v ≤ 8*theta hm z (P t) u := by
    linarith only [hf,ht,hv,hpos']
  unfold payerWeight
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos hpos _),inv_mul_le_iff₀ (pow_pos hpos' _),mul_comm,← mul_pow]
  exact pow_le_pow_left₀ hpos.le hθ 8

def Listed (F : MeshRun (Fin L) κ ν N n H) (m : ℕ) (P : ℝ → ℕ → ℝ) :=
  ∀ j, 1 ≤ j → j ≤ m → ∃ i, ∀ t ∈ Icc (0:ℝ) H, P t j = F.d.X i t

theorem payer_cont (hm : 0 < m) (z : ℕ → ℝ) (hp : Listed F m P) (l : Fin L) :
    ContinuousOn (fun t => payerWeight hm z P (F.a.X l t) t) (Icc (0:ℝ) H) := by
  have hx := (F.a.lip l).continuousOn
  have ht : ContinuousOn (fun t => theta hm z (P t) (F.a.X l t)) (Icc (0:ℝ) H) := by
    unfold theta Glass.Reverse12.raw
    refine continuousOn_const.inf (continuousOn_const.sup ?_)
    refine ContinuousOn.finset_inf'_apply
      (f := fun j (t : ℝ) => candidate z (P t) (F.a.X l t) (j+1)) _ ?_
    intro j hj
    obtain ⟨i,hi⟩ := hp (j+1) (by omega) (by have := Finset.mem_range.mp hj; omega)
    have hl : ContinuousOn (fun t => P t (j+1)) (Icc (0:ℝ) H) :=
      (F.d.lip i).continuousOn.congr hi
    exact (continuousOn_const.add (((hx.sub hl).sup continuousOn_const).div_const 8)).sub hx
  refine (ht.pow 8).inv₀ ?_
  intro t _
  have hn : 0 < theta hm z (P t) (F.a.X l t) :=
    lt_min (by norm_num) (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  exact (pow_pos hn 8).ne'

theorem payer_mono (hm : 0 < m) (z : ℕ → ℝ) (hp : Listed F m P)
    (shape : Shapes F.a F.d F.k y φ w) (l : Fin L)
    (ht : t ∈ Icc (0:ℝ) H) (hs : s ∈ Icc (0:ℝ) H) (he : t ≤ s) :
    payerWeight hm z P (F.a.X l t) t ≤ payerWeight hm z P (F.a.X l s) s := by
  have hn : 0 < theta hm z (P s) (F.a.X l s) :=
    lt_min (by norm_num) (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  unfold payerWeight
  rw [← one_div,← one_div]
  refine one_div_le_one_div_of_le (pow_pos hn 8) (pow_le_pow_left₀ hn.le ?_ 8)
  have hx := (acoustic_secants (F.a.lip l) (shape.left l).1 ht hs he).1
  apply theta_mono
  intro j hj hj'
  obtain ⟨i,hi⟩ := hp j hj hj'
  have hy := (acoustic_secants (F.d.lip i) (shape.right i).1 ht hs he).1
  have ha : max (F.a.X l s-P s j) 0 ≤ max (F.a.X l t-P t j) 0 +
      8*(F.a.X l s-F.a.X l t) := max_le
    (by rw [hi s hs,hi t ht]; linarith only [he,hx,hy,le_max_left (F.a.X l t-F.d.X i t) 0])
    (by linarith only [he,hx,le_max_right (F.a.X l t-P t j) 0])
  unfold candidate
  linarith only [ha]




end RateMap
end Glass.Reverse12.Weighted

