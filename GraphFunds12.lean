import GraphLabels12
import GraphExit12
noncomputable section
open Real Set Filter MeasureTheory
namespace Glass.Evolution12.Run.Graph
open New12
variable {G : FrontHistory} {γ κ X L δ C S D A V M B : ℝ} {K : Set (ℝ × ℝ × ℝ)}
  {u : Path} {Γ : ℝ → ℝ} {Z : Stops G γ Γ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
  {r : Run G ι γ X δ C S K m}

private theorem material (f : SliceFront) : |f.left|+|f.right| ≤ size f ∧
    (|f.left|+|f.right| ≠ 0 → family f ≠ 1) := by
  cases f with
  | auxiliary => simp [SliceFront.left,SliceFront.right,size,SliceFront.physicalMass,SliceFront.extra]
  | wave _ i _ =>
    fin_cases i <;> simp [SliceFront.left,SliceFront.right,size,SliceFront.physicalMass,
      SliceFront.extra,family]

theorem graph_budget (Z : Stops G γ Γ) (hD : WaveConstant γ D K)
    (hi : r.Initial D A V M) :
    (∀ i, (source G Γ i).Small γ V) ∧
    (∑ i, (|(source G Γ i).left|+|(source G Γ i).right|)) ≤ A ∧
    (∑ i, (source G Γ i).extra) ≤ A*V := by
  obtain ⟨hf,hm⟩ := label_mass r hD hi
  refine ⟨fun i => ?_,?_,?_⟩
  · unfold source
    split
    · exact (r.labels hD hi).states _ (Nat.le_of_lt_succ i.1.isLt) i.2
    · trivial
  · unfold MeetingOrder.moving at hm
    apply le_trans _ hm
    exact selected_cost r Z _ _ (fun j _ => (material _).1)
      (fun j hj l hl => ⟨r.born l,by rw [(owns hl).2.2]; exact (material _).2 hj⟩)
  · refine (selected_cost r Z _ _ (fun j _ => (sizes _).2.2.1) ?_).trans hf
    intro j hj l hl
    exact (r.labels hD hi).initial l ((owns hl).2.2.trans ((sizes _).2.2.2.2.2 hj))

theorem time_six (Z : Stops G γ Γ) (hend : G.t (G.N+1) = 8)
    (hΓ : ∀ x, 6 ≤ Γ x) (j : Edge G) (hj : across G Γ j.1 j.2) :
    6 ≤ Z.t j.1 j.2 := by
  have hk := Nat.le_of_lt_succ j.1.isLt
  rcases (Z.valid _ hk j.2).2.eq_or_lt with ht | ht
  · rw [ht]
    rcases hk.eq_or_lt with he|he
    · rw [he,hend]
      norm_num
    · exact (hΓ _).trans (lt_of_not_ge (fun hh => hj.2 ⟨he,hh⟩)).le
  exact (hΓ _).trans (Z.lower _ hk _ ht)

theorem graph_fresh (Z : Stops G γ Γ) (hD : WaveConstant γ D K)
    (hi : r.Initial D A V M) (hend : G.t (G.N+1) = 8)
    (hX : X ≤ 4) (hΓ : ∀ x, 6 ≤ Γ x) :
    (∑ i, if Z.place i ≤ X then |(source G Γ i).right| else 0) ≤ A*V ∧
    (∑ i, if 0 < Z.place i then |(source G Γ i).left| else 0) ≤ A*V := by
  have hf := (label_mass r hD hi).1
  constructor
  · refine (selected_cost r Z _ _ ?_ ?_).trans hf
    · intro j hj
      split at hj
      · rename_i hz
        rw [ite_eq_left hz]
        exact ((sizes _).2.2.2.2.1 (abs_ne_zero.mp hj)).2
      contradiction
    intro j hj l hl
    split at hj
    · rename_i hx
      by_contra! hn
      obtain ⟨ha,hl',he⟩ := owns hl
      have hk := Nat.le_of_lt_succ j.1.isLt
      have ho := exit_position r hX hk (j := j.2) hl' (Nat.eq_zero_of_le_zero hn)
        (Z.valid _ hk j.2) (time_six Z hend hΓ j ha)
      exact hx.not_gt (ho.2 (he.trans ((sizes _).2.2.2.2.1 (abs_ne_zero.mp hj)).1))
    contradiction
  · refine (selected_cost r Z _ _ ?_ ?_).trans hf
    · intro j hj
      split at hj
      · rename_i hz
        rw [ite_eq_left hz]
        exact ((sizes _).2.2.2.1 (abs_ne_zero.mp hj)).2
      contradiction
    intro j hj l hl
    split at hj
    · rename_i hx
      by_contra! hn
      obtain ⟨ha,hl',he⟩ := owns hl
      have hk := Nat.le_of_lt_succ j.1.isLt
      have ho := exit_position r hX hk (j := j.2) hl' (Nat.eq_zero_of_le_zero hn)
        (Z.valid _ hk j.2) (time_six Z hend hΓ j ha)
      exact hx.not_gt (ho.1 (he.trans ((sizes _).2.2.2.1 (abs_ne_zero.mp hj)).1))
    contradiction

end Glass.Evolution12.Run.Graph
