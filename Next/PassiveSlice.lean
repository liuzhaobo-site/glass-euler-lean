import Next.PassiveSum
import Next.SliceFront

open Set
namespace Glass

/-- A surviving label may change speed at each binary event. -/
def DirectFlight (a b x : ℝ) (right : Bool) : Prop :=
  ∃ (n : ℕ) (t X v : ℕ → ℝ),
    StrictMonoOn t (Iic n) ∧ t 0 = 0 ∧ t n = 4 ∧
    X 0 ∈ Icc a b ∧ X n = x ∧
    (∀ k < n, X (k+1) = X k + (t (k+1)-t k)*v k) ∧
    (∀ k < n, if right then 1/2 < v k else v k < -(1/2))

theorem DirectFlight.outside {a b x : ℝ} {d : Bool}
    (h : DirectFlight a b x d) (hab : b-a ≤ 2) : if d then b < x else x < a := by
  obtain ⟨n,t,X,v,ht,h₀,hn,hx,rfl,he,hv⟩ := h
  have H := passive_exit_velocity hab t X v ht h₀ hn hx he
  cases d
  · exact H.1 hv
  · exact H.2 hv

noncomputable def acousticSlice {ι : Type*} [Fintype ι] (γ : ℝ)
    (x : ι → ℝ) (f : ι → SliceFront) (y : ℝ) :=
  acousticPair (leftTailSum x (fun i => ((f i).deltaState γ).1) y,
    leftTailSum x (fun i => ((f i).deltaState γ).2.1) y)

theorem passive_slice {γ : ℝ} (hg : 1 < γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ι : Type} [Fintype ι]
      (x : ι → ℝ) (f : ι → SliceFront) (fresh : ι → ℝ)
      {a b A V : ℝ}, b-a ≤ 2 → 0 ≤ A → 0 ≤ V → V ≤ 1 →
    (∀ i, (f i).Small γ V) →
    (∑ i, (((f i).deltaState γ).2.1 - ((f i).deltaState γ).1)) = 0 →
    (∑ i, (|(f i).left|+|(f i).right|)) ≤ A →
    (∑ i, (f i).extra) ≤ A*V →
    (∀ i, 0 ≤ fresh i) → (∑ i, fresh i) ≤ A*V →
    (∀ i, fresh i < |(f i).left| → DirectFlight a b (x i) false) →
    (∀ i, fresh i < |(f i).right| → DirectFlight a b (x i) true) →
    (⨆ y ∈ Icc a b, ENNReal.ofReal ‖acousticSlice γ x f y‖) +
      eVariationOn (acousticSlice γ x f) (Icc a b) ≤ ENNReal.ofReal (D*A*V) := by
  obtain ⟨C,hC,H⟩ := SliceFront.channels hg
  refine ⟨20*(C+2),by positivity,?_⟩
  intro ι _ x f fresh a b A V hab hA hV hv hs hz htot haux hn hm hl hr
  have hB : A*V ≤ (C+2)*A*V := by
    linarith only [show 0 ≤ C*A*V by positivity,show 0 ≤ A*V by positivity]
  refine passive_sum x (fun i => ((f i).deltaState γ).1)
    (fun i => ((f i).deltaState γ).2.1) (fun i => (f i).left)
    (fun i => (f i).right) (fun i => (f i).cost C V)
    (C := C+2) (A := A) (V := V) hz (fun i => H hV hv _ (hs i)) ?_ ?_ ?_
  · unfold SliceFront.cost
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left htot (mul_nonneg hC.le hV),haux]
  · refine (Finset.sum_le_sum (s := Finset.univ) (g := fresh) ?_).trans (hm.trans hB)
    intro i _
    split
    · rename_i h
      exact le_of_not_gt fun he => (show b < x i from (hr i he).outside hab).not_ge h
    exact hn i
  · refine (Finset.sum_le_sum (s := Finset.univ) (g := fresh) ?_).trans (hm.trans hB)
    intro i _
    split
    · rename_i h
      exact le_of_not_gt fun he => (show x i < a from (hl i he).outside hab).not_ge h.le
    exact hn i

end Glass

