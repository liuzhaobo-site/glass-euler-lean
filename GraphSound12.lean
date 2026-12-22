import GraphSection12
noncomputable section
open Real Set Filter MeasureTheory
namespace Glass.Evolution12.Run.Graph
open New12
variable {G : FrontHistory} {γ κ X L δ C S D A V M B : ℝ} {K : Set (ℝ × ℝ × ℝ)}
  {u : Path} {Γ : ℝ → ℝ} {Z : Stops G γ Γ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
  {r : Run G ι γ X δ C S K m}

/-- Additive chart coordinates are reconstructed by the signed jumps
at graph intersections, including the synthetic fronts. -/
theorem chart_trace (Z : Stops G γ Γ)
    (he : G.Evolves γ δ M B S K (reference γ) u)
    (hκ : 0 < κ) (h : Secants G Γ κ) (hΓ : ∀ x, Γ x ∈ Icc 0 8)
    (F : State → ℝ) (J : (ℝ × ℝ × ℝ) → ℝ)
    (hF : ∀ p, F (rowGas γ p) = J p) (hJ : ∀ p q, J (q-p) = J q - J p)
    (x : ℝ) :
    leftTailSum Z.place (fun j => J ((source G Γ j).deltaState γ)) x =
      F (u (Γ x) x) - F (reference γ) := by
  let w := fun k (i : Fin (G.b k).m) => J (((G.b k).f i).deltaState γ)
  have hr : Represents G w (fun t y => F (u t y) - F (reference γ)) := by
    intro k hk t ht y
    obtain ⟨hm,hf,_,_,hp,_,_⟩ := he.2.2.2.2 k hk
    have hj (i : Fin (G.b k).m) : w k i = J ((G.b k).p (i.val+1)) - J ((G.b k).p i.val) := by
      unfold w
      rw [(hf i).deltaState_eq,hJ]
    change _ = F (u t y) - F (reference γ)
    rw [(hm t ht).2,← hp,show w k = (fun i => J ((G.b k).p (i.val+1)) - J ((G.b k).p i.val)) from funext hj]
    simp only [slabProfile,slabState,hF,
      tail_reconstruction _ (fun j => J ((G.b k).p j)) (hm t ht).1 y]
  have hz : J 0 = 0 := by simpa using hJ 0 0
  refine Eq.trans ?_ (projection Z w _ hr he.2.1 he.2.2.1 he.2.2.2.1 hκ h hΓ x)
  unfold leftTailSum
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases ha : across G Γ j.1 j.2 <;> simp [source,ha,hz,w,SliceFront.deltaState]

theorem graph_sound (hg : 1 < γ) (Z : Stops G γ Γ)
    (he : G.Evolves γ δ M B S K (reference γ) u)
    (hκ : 0 < κ) (h : Secants G Γ κ) (hΓ : ∀ x, Γ x ∈ Icc 0 8) (x : ℝ) :
    acousticSlice γ Z.place (source G Γ) x =
      p2 γ (u (Γ x) x) - p2 γ (reference γ) := by
  have hq := chart_trace Z he hκ h hΓ (fun z => log (pressure γ z)) Prod.fst
    (fun _ => by rw [rowGas,gasState_pressure hg,Real.log_exp]) (fun _ _ => rfl) x
  have hv := chart_trace Z he hκ h hΓ (fun z => z 1) (fun p => p.2.1)
    (fun _ => rfl) (fun _ _ => rfl) x
  rw [acousticSlice,hq,hv,p2,p2,← map_sub]
  rfl

theorem to_right (Z : Stops G γ Γ)
    (he : G.Evolves γ δ M B S K (reference γ) u)
    (hΓ : ∀ x, Γ x ∈ Icc 0 8) :
    ∃ x, (∀ j, Z.place j ≤ x) ∧ u (Γ x) x = reference γ := by
  let top := fun j : Edge G => max (slabPos (G.b j.1) (G.t j.1) j.2)
    (slabPos (G.b j.1) (G.t (j.1.val+1)) j.2)
  obtain ⟨x,hx⟩ := (finite_range top).bddAbove
  have ha (k : ℕ) (hk : k ≤ G.N) (i : Fin (G.b k).m) (t : ℝ)
      (ht : t ∈ Icc (G.t k) (G.t (k+1))) : slabPos (G.b k) t i ≤ x := by
    have hmx : max (slabPos (G.b k) (G.t k) i) (slabPos (G.b k) (G.t (k+1)) i) ≤ x :=
      hx (mem_range_self (f := top) ⟨⟨k,Nat.lt_succ_of_le hk⟩,i⟩)
    rcases le_total 0 ((G.b k).s i) with hs|hs
    · exact (add_le_add_right (mul_le_mul_of_nonneg_left ht.2 hs) _).trans (max_le_iff.mp hmx).2
    · exact (add_le_add_right (mul_le_mul_of_nonpos_left ht.1 hs) _).trans (max_le_iff.mp hmx).1
  refine ⟨x,fun j => ha _ (Nat.le_of_lt_succ j.1.isLt) j.2 _ (Z.valid _ (Nat.le_of_lt_succ j.1.isLt) _),?_⟩
  obtain ⟨k,hk,ht⟩ := partition_cover G.t (Nat.succ_pos G.N)
    (show Γ x ∈ Icc (G.t 0) (G.t (G.N+1)) by rw [he.2.2.1,he.2.2.2.1]; exact hΓ x)
  have hk' := Nat.le_of_lt_succ hk
  obtain ⟨hm,_,_,_,hp,ht',_⟩ := he.2.2.2.2 k hk'
  rw [(hm _ ht).2,slabProfile,Finset.filter_true_of_mem (fun i _ => ha k hk' i _ ht),
    Finset.card_univ,Fintype.card_fin,slabState,ht']
  exact hp

theorem total_zero (hg : 1 < γ) (Z : Stops G γ Γ)
    (he : G.Evolves γ δ M B S K (reference γ) u)
    (hκ : 0 < κ) (h : Secants G Γ κ) (hΓ : ∀ x, Γ x ∈ Icc 0 8) :
    (∑ j : Edge G, (((source G Γ j).deltaState γ).2.1 - ((source G Γ j).deltaState γ).1)) = 0 := by
  obtain ⟨x,hx,hxe⟩ := to_right Z he hΓ
  have hq := chart_trace Z he hκ h hΓ (fun z => log (pressure γ z)) Prod.fst
    (fun _ => by rw [rowGas,gasState_pressure hg,Real.log_exp]) (fun _ _ => rfl) x
  have hv := chart_trace Z he hκ h hΓ (fun z => z 1) (fun p => p.2.1)
    (fun _ => rfl) (fun _ _ => rfl) x
  simp only [leftTailSum,hx,ite_true,hxe,sub_self] at hq hv
  rw [Finset.sum_sub_distrib,hv,hq,sub_zero]

end Glass.Evolution12.Run.Graph
