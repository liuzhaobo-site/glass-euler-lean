import Next.ContinuingStep
import Next.FanDivision

open Set
namespace Glass

variable {γ x y u v X Y t : ℝ} {i j : Fin 3} {p : ℝ × ℝ × ℝ}

/-- The closed speed interval of a positive step. For contacts this forces zero speed. -/
def PositiveSpeed (γ : ℝ) (i : Fin 3) (x : ℝ) (p : ℝ × ℝ × ℝ) (u : ℝ) : Prop :=
  0 < x → u ∈ Icc (fanSpeed γ i p) (fanSpeed γ i (spaceWave γ i x p))

theorem positive_speed_lt (hg : 1 < γ) (hi : i = 0 ∨ i = 2) (hx : 0 < x)
    (p : ℝ × ℝ × ℝ) : fanSpeed γ i p < fanSpeed γ i (spaceWave γ i x p) := by
  have h := fanSpeed_strictMono hg hi p (mem_Ici.mpr (le_refl 0))
    (mem_Ici.mpr hx.le) hx
  simpa only [spaceWave_zero hg] using h

/-- An open interval for generic speed selection, with arbitrarily small
displacement from the speed at the right end of the rarefaction step. -/
theorem positive_interval (hg : 1 < γ) (hi : i = 0 ∨ i = 2) (hx : 0 < x)
    (p : ℝ × ℝ × ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ l r : ℝ, l < r ∧ ∀ u ∈ Ioo l r,
      u ∈ Ioo (fanSpeed γ i p) (fanSpeed γ i (spaceWave γ i x p)) ∧
      |u - fanSpeed γ i (spaceWave γ i x p)| < ε := by
  let r := fanSpeed γ i (spaceWave γ i x p)
  refine ⟨max (fanSpeed γ i p) (r-ε),r,
    max_lt (positive_speed_lt hg hi hx p) (sub_lt_self _ he),?_⟩
  rintro u ⟨hl,hr⟩
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hl
  refine ⟨⟨h₁,hr⟩,?_⟩
  change |u-r| < ε
  rw [abs_of_neg (sub_neg.mpr hr)]
  linarith only [h₂]

theorem positive_endpoint_speed (hg : 1 < γ) (i : Fin 3) (x : ℝ)
    (p : ℝ × ℝ × ℝ) :
    PositiveSpeed γ i x p (fanSpeed γ i (spaceWave γ i x p)) := by
  intro hx
  refine ⟨?_,le_rfl⟩
  by_cases hi : i = 1
  · simp [fanSpeed,hi]
  exact (positive_speed_lt hg (by omega) hx p).le

/-- For the endpoint convention, two acoustic steps separate even if
they are born at the same position. -/
theorem positive_separation (hg : 1 < γ) (hi : i = 0 ∨ i = 2) (hx : 0 < x)
    (hy : 0 < y) (p : ℝ × ℝ × ℝ) (hXY : X ≤ Y) (ht : 0 < t) :
    X + t * fanSpeed γ i (spaceWave γ i x p) <
      Y + t * fanSpeed γ i (spaceWave γ i y (spaceWave γ i x p)) := by
  rw [spaceWave_add hg i hx.le hy.le]
  exact add_lt_add_of_le_of_lt hXY (mul_lt_mul_of_pos_left
    (fanSpeed_strictMono hg hi p hx.le (add_pos hx hy).le (lt_add_of_pos_right _ hy)) ht)

/-- With speeds in the two closed characteristic intervals, the shared
state separates the speeds. A pair starting apart cannot collide. -/
theorem positive_order (hu : PositiveSpeed γ i x p u)
    (hv : PositiveSpeed γ i y (spaceWave γ i x p) v)
    (hx : 0 < x) (hy : 0 < y) : u ≤ v :=
  (hu hx).2.trans (hv hy).1

theorem positive_no_meeting (hu : PositiveSpeed γ i x p u)
    (hv : PositiveSpeed γ i y (spaceWave γ i x p) v)
    (hx : 0 < x) (hy : 0 < y) (hXY : X < Y) (ht : 0 ≤ t) :
    X + t*u < Y + t*v :=
  add_lt_add_of_lt_of_le hXY (mul_le_mul_of_nonneg_left (positive_order hu hv hx hy) ht)

/-- At a meeting the speed conditions discharge the same-family sign
restriction in both one-step growth estimates. -/
theorem continuing_meeting (hu : PositiveSpeed γ i x p u)
    (hv : PositiveSpeed γ j y (spaceWave γ i x p) v)
    (hXY : X < Y) (ht : 0 < t) (he : X + t*u = Y + t*v)
    {C : ℝ} {a : ℝ × ℝ × ℝ} (hc : 0 ≤ C)
    (ha : ‖a - (waveSlot i x + waveSlot j y)‖ ≤ C * |x| * |y|) :
    (0 < x → max (waveComponent i a) 0 ≤ x * (1+C * |y|)) ∧
    (0 < y → max (waveComponent j a) 0 ≤ y * (1+C * |x|)) := by
  have h (hij : i = j) (hx : 0 < x) (hy : 0 < y) : False := by
    subst j
    exact (positive_no_meeting hu hv hx hy hXY ht.le).ne he
  exact ⟨fun hx => continuing_step i j hx (fun hij => le_of_not_gt (h hij hx)) hc ha,
    fun hy => continuing_step_right i j hy (fun hij => le_of_not_gt (fun hx => h hij hx hy)) hc ha⟩

end Glass
