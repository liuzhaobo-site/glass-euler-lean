import Paper.Sections.Allocation
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.MetricSpace.Lipschitz

/-! §8. Uniform dependence for the two-coordinate row solve. The determinant
margin and the inverse bound depend only on the fixed reference h. -/
noncomputable section
open Set
namespace Glass
variable {h a b c d p q f y a' b' c' d' p' q' f' y' : ℝ}

/-- The residual equation after changing both the column entries and the load. -/
theorem crossingEq.sub (e : crossingEq a b c d p q f y)
    (e' : crossingEq a' b' c' d' p' q' f' y') :
    crossingEq a b c d
      (p-p' - ((a-a')*f' + (b-b')*y'))
      (q-q' - ((c-c')*f' + (d-d')*y')) (f-f') (y-y') := by
  constructor
  · linear_combination e.1 - e'.1
  · linear_combination e.2 - e'.2

/-- No sign or relative size condition on the two components of the load. -/
theorem NearCrossing.bound (H : NearCrossing h a b c d)
    (e : crossingEq a b c d p q f y) :
    |f| + |y| ≤ (2 / min h 1) * (|p| + |q|) := by
  have hh := H.pos
  have h₁ : 7*h/4 * |f| ≤ |p| + 1/4 * |y| := by
    have ha : 7*h/4 ≤ |a| := by linarith only [(abs_le.mp H.row₁).2,neg_le_abs a]
    refine (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans ?_
    rw [← abs_mul,eq_sub_of_add_eq e.1]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right H.mix₁ (abs_nonneg _)
  have h₂ : 3/4 * |y| ≤ |q| + h/4 * |f| := by
    have hd : 3/4 ≤ |d| := by linarith only [(abs_le.mp H.row₂).2,neg_le_abs d]
    refine (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans ?_
    rw [← abs_mul,show d*y = q-c*f by linarith only [e.2]]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right H.mix₂ (abs_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (min_le_left h 1) (abs_nonneg f),
    mul_le_mul_of_nonneg_right (min_le_right h 1) (abs_nonneg y),
    mul_nonneg hh.le (abs_nonneg f)]

private theorem load_error (s t u w : ℝ) :
    |s-(t*u+w*y)| ≤ |s| + (|t|+|w|) * (|u|+|y|) := by
  refine (abs_sub _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
  rw [abs_mul,abs_mul]
  nlinarith only [mul_nonneg (abs_nonneg t) (abs_nonneg y),
    mul_nonneg (abs_nonneg w) (abs_nonneg u)]

theorem NearCrossing.perturb (H : NearCrossing h a b c d)
    (e : crossingEq a b c d p q f y) (e' : crossingEq a' b' c' d' p' q' f' y') :
    |f-f'| + |y-y'| ≤ (2 / min h 1) *
      (|p-p'| + |q-q'| + (|a-a'| + |b-b'| + |c-c'| + |d-d'|) * (|f'| + |y'|)) := by
  have hh := H.pos
  apply (H.bound (e.sub e')).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (add_le_add (load_error (y := y') (p-p') (a-a') f' (b-b'))
    (load_error (y := y') (q-q') (c-c') f' (d-d'))).trans_eq (by ring)

/-- The two rows may differ. Only the primed load needs an a priori bound. -/
theorem NearCrossing.lipschitz (H : NearCrossing h a b c d)
    (H' : NearCrossing h a' b' c' d') (e : crossingEq a b c d p q f y)
    (e' : crossingEq a' b' c' d' p' q' f' y') {B : ℝ} (hb : |p'|+|q'| ≤ B) :
    |f-f'| + |y-y'| ≤ (2 / min h 1) * (1 + (2 / min h 1) * B) *
      (|a-a'| + |b-b'| + |c-c'| + |d-d'| + |p-p'| + |q-q'|) := by
  have hh := H.pos
  let K := 2 / min h 1
  have hk : 0 ≤ K := by unfold K; positivity
  have hw : |f'| + |y'| ≤ K * B := (H'.bound e').trans (mul_le_mul_of_nonneg_left hb hk)
  have hkB : 0 ≤ K * B := le_trans (by positivity) hw
  apply (H.perturb e e').trans
  rw [mul_assoc K (1 + K * B)]
  apply mul_le_mul_of_nonneg_left _ hk
  let D := |a-a'| + |b-b'| + |c-c'| + |d-d'|
  have hd : 0 ≤ D := by unfold D; positivity
  have h₁ := mul_le_mul_of_nonneg_left hw hd
  have h₂ := mul_nonneg hkB (abs_nonneg (p-p'))
  have h₃ := mul_nonneg hkB (abs_nonneg (q-q'))
  change |p-p'| + |q-q'| + D * (|f'| + |y'|) ≤ (1 + K * B) * (D + |p-p'| + |q-q'|)
  linarith only [hd,h₁,h₂,h₃]

theorem NearCrossing.formula (H : NearCrossing h a b c d)
    (e : crossingEq a b c d p q f y) :
    f = (d*p-b*q)/(a*d-b*c) ∧ y = (a*q-c*p)/(a*d-b*c) := by
  have hdet := (H.pos.trans_le H.det.1).ne'
  constructor <;> rw [eq_div_iff hdet]
  · linear_combination d * e.1 - b * e.2
  · linear_combination a * e.2 - c * e.1

/-- Joint continuity, without any global bound on the load. -/
theorem crossing_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X}
    {a b c d p q f y : X → ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (hc : ContinuousOn c s) (hd : ContinuousOn d s) (hp : ContinuousOn p s)
    (hq : ContinuousOn q s) (hn : ∀ x ∈ s, NearCrossing h (a x) (b x) (c x) (d x))
    (he : ∀ x ∈ s, crossingEq (a x) (b x) (c x) (d x) (p x) (q x) (f x) (y x)) :
    ContinuousOn f s ∧ ContinuousOn y s := by
  have ht := (ha.mul hd).sub (hb.mul hc)
  have hz (x : X) (hx : x ∈ s) : a x*d x-b x*c x ≠ 0 :=
    ((hn x hx).pos.trans_le (hn x hx).det.1).ne'
  exact ⟨(((hd.mul hp).sub (hb.mul hq)).div ht hz).congr
    (fun x hx => ((hn x hx).formula (he x hx)).1),
    (((ha.mul hq).sub (hc.mul hp)).div ht hz).congr
    (fun x hx => ((hn x hx).formula (he x hx)).2)⟩

open scoped NNReal

/-- A common parameter Lipschitz constant for the two output coordinates. -/
theorem crossing_lipschitzOnWith {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {a b c d p q f y : X → ℝ} {L : ℝ≥0} {B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (ha : LipschitzOnWith L a s) (hb : LipschitzOnWith L b s)
    (hc : LipschitzOnWith L c s) (hd : LipschitzOnWith L d s)
    (hp : LipschitzOnWith L p s) (hq : LipschitzOnWith L q s)
    (hn : ∀ x ∈ s, NearCrossing h (a x) (b x) (c x) (d x))
    (he : ∀ x ∈ s, crossingEq (a x) (b x) (c x) (d x) (p x) (q x) (f x) (y x))
    (hv : ∀ x ∈ s, |p x|+|q x| ≤ B) :
    LipschitzOnWith ⟨(2 / min h 1) * (1 + (2 / min h 1)*B) * (6*(L:ℝ)), by positivity⟩
      (fun x => (f x,y x)) s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx z hz
  have hrow := (hn x hx).lipschitz (hn z hz) (he x hx) (he z hz) (hv z hz)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  refine (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hrow.trans ?_)
  change _ ≤ (2 / min h 1) * (1 + (2 / min h 1)*B) * (6*(L:ℝ)) * dist x z
  rw [mul_assoc _ (6 * (L : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hL {u : X → ℝ} (hu : LipschitzOnWith L u s) :
      |u x-u z| ≤ (L:ℝ) * dist x z := by
    rw [← Real.dist_eq]
    exact hu.dist_le_mul x hx z hz
  linarith only [hL ha,hL hb,hL hc,hL hd,hL hp,hL hq]

end Glass
