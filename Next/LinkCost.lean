import Next.UniqueFresh
import Next.PredMass

open Finset
namespace Glass.EntropyRows

theorem link_cost (P : EntropyRows) (next : P.Edge → Option P.Edge)
    {α : Type} [DecidableEq α] (w : α → ℝ) (born : α → ℕ)
    (rank : P.Edge → ℕ) (s : Finset α) (E : Bool → P.Edge → Finset α)
    (hw : ∀ a, 0 ≤ w a) (hs : ∀ d i, ∀ a ∈ E d i, a ∈ s)
    (hm : ∀ d i, P.linkMass d i = ∑ a ∈ E d i, w a)
    (hu : ∀ d i e j, rank i = rank j → ∀ a ∈ E d i, a ∈ E e j → d = e ∧ i = j)
    (hp : ∀ d i, ∀ a ∈ E d i, born a ≠ rank i → ∃ j, next j = some i ∧ a ∈ E d j) :
    P.linkBirths next false + P.linkBirths next true ≤ ∑ a ∈ s, w a := by
  have h (d : Bool) : P.linkBirths next d ≤
      ∑ i, ∑ a ∈ (E d i).filter (fun a => born a = rank i), w a := by
    unfold linkBirths
    simp only [hm]
    exact sum_le_sum fun i _ => pred_mass (E d) w next born rank hw (hp d) i
  let I := P.Edge ⊕ P.Edge
  let F : I → Finset α := Sum.elim (E false) (E true)
  let R : I → ℕ := Sum.elim rank rank
  have hsub : ∀ i, ∀ a ∈ F i, a ∈ s := by
    rintro (i|i)
    · exact hs false i
    · exact hs true i
  have huniq : ∀ i j, R i = R j → ∀ a ∈ F i, a ∈ F j → i = j := by
    rintro (i|i) (j|j) hr a hi hj
    · exact congrArg Sum.inl (hu false i false j hr a hi hj).2
    · cases (hu false i true j hr a hi hj).1
    · cases (hu true i false j hr a hi hj).1
    · exact congrArg Sum.inr (hu true i true j hr a hi hj).2
  have he := unique_fresh F w born R s hw hsub huniq
  rw [Fintype.sum_sum_type] at he
  exact (add_le_add (h false) (h true)).trans he

end Glass.EntropyRows
