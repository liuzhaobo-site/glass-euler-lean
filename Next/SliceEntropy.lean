import Next.SliceFront
import Next.TailVariation

open Set
namespace Glass

namespace SliceFront

def Moves (x y : ℝ) : SliceFront → Prop
  | wave _ i _ => if i = 0 then y ≤ x else if i = 1 then y = x else x ≤ y
  | auxiliary _ => x ≤ y

noncomputable def shockMass : SliceFront → ℝ
  | wave _ i σ => if i = 1 then 0 else max (-σ) 0
  | auxiliary _ => 0

noncomputable def errorS : SliceFront → ℝ
  | wave _ _ _ => 0
  | auxiliary e => -e.2.2

private theorem step_eq {x y : ℝ} (h : x ≤ y) (z d : ℝ) :
    (if y ≤ z then -d else 0) - (if x ≤ z then -d else 0) =
      (Ico x y).indicator (fun _ => d) z := by
  by_cases hy : y ≤ z
  · simp [indicator,hy,h.trans hy,hy.not_gt]
  · by_cases hx : x ≤ z <;> simp [indicator,hy,hx,lt_of_not_ge hy]

/-- Spatial jumps are read from left to right. An auxiliary front
moves right, so its entropy contribution is minus its spatial jump. -/
theorem entropy_move {x y : ℝ} (γ : ℝ) (f : SliceFront) (h : f.Moves x y) (z : ℝ) :
    (if y ≤ z then (f.deltaState γ).2.2 else 0) -
      (if x ≤ z then (f.deltaState γ).2.2 else 0) =
    (Ico (min x y) (max x y)).indicator (fun _ => jump γ f.shockMass) z +
      (Ico x y).indicator (fun _ => f.errorS) z := by
  cases f with
  | auxiliary e =>
    change x ≤ y at h
    simpa [errorS,deltaState,shockMass] using step_eq h z (-e.2.2)
  | wave p i σ =>
    fin_cases i
    · change y ≤ x at h
      have he := step_eq h z (jump γ (max (-σ) 0))
      simp [spaceWave,deltaState,shockMass,errorS,min_eq_right h,max_eq_left h]
      rw [← he]
      split <;> split <;> ring
    · change y = x at h
      subst y
      simp [errorS,shockMass]
    · change x ≤ y at h
      simpa [spaceWave,deltaState,shockMass,errorS,min_eq_left h,max_eq_right h] using
        step_eq h z (jump γ (max (-σ) 0))

end SliceFront

end Glass

