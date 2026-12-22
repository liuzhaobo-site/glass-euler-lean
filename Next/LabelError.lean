import Next.CrossLabel
import Mathlib.Tactic.Positivity
import Next.RemainderLimit
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set Filter
open scoped Topology
namespace Glass.Tilt

/-- Characteristic position and carried invariant, before time differentiation. -/
def orbit (X : Labels) (i : Bool) (t x : ℝ) : ℝ × ℝ :=
  (flowX X i (t,x),(X i (t,x)).2)

def residual (X P : Labels) (i : Bool) (t x y : ℝ) :=
  orbit X i t y - orbit X i t x - (y-x) • P i (t,x)

def rates (h : ℝ) (X P : Labels) (ρ : ℝ) : Set ℝ :=
  insert 0 {a | ∃ i t x y, t ∈ Icc (-h) h ∧ |y-x| ≤ ρ ∧
    a = ‖residual X P i t x y‖ / |y-x|}

def labelError (h : ℝ) (X P : Labels) (ρ : ℝ) := sSup (rates h X P ρ)

variable {h ρ M C : ℝ} {X P : Labels}

theorem rates_bound (hc : 0 ≤ C)
    (hb : ∀ i t x y, t ∈ Icc (-h) h → |y-x| ≤ ρ →
      ‖residual X P i t x y‖ ≤ C * |y-x|) :
    C ∈ upperBounds (rates h X P ρ) := by
  rintro a (ha|⟨i,t,x,y,ht,hy,rfl⟩)
  · exact ha.le.trans hc
  rcases (abs_nonneg (y-x)).eq_or_lt with h₀|h₀
  · simpa only [← h₀,div_zero] using hc
  exact (div_le_iff₀ h₀).mpr (hb i t x y ht hy)

theorem labelError_le (hc : 0 ≤ C)
    (hb : ∀ i t x y, t ∈ Icc (-h) h → |y-x| ≤ ρ →
      ‖residual X P i t x y‖ ≤ C * |y-x|) :
    labelError h X P ρ ≤ C :=
  csSup_le ⟨0,Or.inl rfl⟩ (rates_bound hc hb)

theorem admissible.rates_bdd (hx : admissible M X) (hm : 1 ≤ M)
    (hp : ∀ i p, ‖P i p‖ ≤ 2*M) (h ρ : ℝ) :
    BddAbove (rates h X P ρ) := by
  have hm' := zero_le_one.trans hm
  refine ⟨4*M,rates_bound (by positivity) ?_⟩
  intro i t x y _ _
  have ho : ‖orbit X i t y - orbit X i t x‖ ≤ 2*M * |y-x| := by
    rw [← dist_eq_norm_sub,Prod.dist_eq]
    simp only [orbit,Real.dist_eq,max_le_iff]
    have hle := mul_le_mul_of_nonneg_right hm (abs_nonneg (y-x))
    constructor
    · linarith only [hx.flow_lip i t y x,hle,abs_nonneg (y-x)]
    · linarith only [(hx i t y x).2,hle,abs_nonneg (y-x)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  linarith only [ho,mul_le_mul_of_nonneg_left (hp i (t,x)) (abs_nonneg (y-x))]

theorem rate_control (hb : BddAbove (rates h X P ρ)) (i : Bool) {t : ℝ}
    (ht : t ∈ Icc (-h) h) {x y : ℝ} (hy : |y-x| ≤ ρ) :
    ‖residual X P i t x y‖ ≤ labelError h X P ρ * |y-x| := by

  rcases (abs_nonneg (y-x)).eq_or_lt with h₀|h₀
  · have he := sub_eq_zero.mp (abs_eq_zero.mp h₀.symm)
    subst y
    simp [residual]
  exact (div_le_iff₀ h₀).mp (le_csSup hb (Or.inr ⟨i,t,x,y,ht,hy,rfl⟩))

theorem labelError_nonneg (hb : BddAbove (rates h X P ρ)) :
    0 ≤ labelError h X P ρ := le_csSup hb (Or.inl rfl)

theorem labelError_mono (hb : ∀ r, BddAbove (rates h X P r)) :
    MonotoneOn (labelError h X P) (Ioi 0) := by
  intro a _ b _ hab
  apply csSup_le (show (rates h X P a).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro c (hc|⟨i,t,x,y,ht,hy,rfl⟩)
  · exact hc.le.trans (labelError_nonneg (hb b))
  exact le_csSup (hb b) (Or.inr ⟨i,t,x,y,ht,hy.trans hab,rfl⟩)

theorem orbit_deriv (hb : ∀ r, BddAbove (rates h X P r))
    (he : Tendsto (labelError h X P) (𝓝[>] 0) (𝓝 0))
    (i : Bool) {t : ℝ} (ht : t ∈ Icc (-h) h) (x : ℝ) :
    HasDerivAt (orbit X i t) (P i (t,x)) x := by
  rw [hasDerivAt_iff_tendsto]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,hlt⟩ := (eventually_mem_nhdsWithin.and (he.eventually (gt_mem_nhds hε))).exists
  filter_upwards [Metric.ball_mem_nhds x (show 0 < r from hr)] with y hy
  rw [Metric.mem_ball] at hy
  rw [Real.dist_eq] at hy
  change dist (‖y-x‖⁻¹ * ‖residual X P i t x y‖) 0 < ε
  rw [Real.dist_eq, sub_zero,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rcases (abs_nonneg (y-x)).eq_or_lt with h₀|h₀
  · rw [← h₀,inv_zero,zero_mul]; exact hε
  refine lt_of_le_of_lt (b := labelError h X P r) ((inv_mul_le_iff₀ h₀).mpr
    (by rw [mul_comm]; exact rate_control (hb r) i ht hy.le)) hlt

end Glass.Tilt

