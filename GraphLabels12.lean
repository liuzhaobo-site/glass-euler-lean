import GraphSection12
noncomputable section
open Real Set Filter MeasureTheory
namespace Glass.Evolution12.Run.Graph
open New12
variable {G : FrontHistory} {γ κ X L δ C S D A V M B : ℝ} {K : Set (ℝ × ℝ × ℝ)}
  {u : Path} {Γ : ℝ → ℝ} {Z : Stops G γ Γ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
  {r : Run G ι γ X δ C S K m}

def owners (r : Run G ι γ X δ C S K m) (Γ : ℝ → ℝ) (j : Edge G) :=
  if across G Γ j.1 j.2 then r.occ j.1 j.2.val else ∅

theorem owns {j : Edge G} {l : ι} (hl : l ∈ owners r Γ j) :
    across G Γ j.1 j.2 ∧ l ∈ r.occ j.1 j.2.val ∧
    r.tr.order.family l = family (source G Γ j) := by
  unfold owners at hl
  split at hl
  · rename_i h
    obtain ⟨hb,hd,hp⟩ := r.mem_occ.mp hl
    refine ⟨h,hl,?_⟩
    rw [source,ite_eq_left h]
    exact (r.aligned _ (Nat.le_of_lt_succ j.1.isLt) j.2 l hb hd hp).1
  · simp at hl

theorem owners_mass (r : Run G ι γ X δ C S K m) (Γ : ℝ → ℝ) (j : Edge G) :
    size (source G Γ j) = ∑ l ∈ owners r Γ j, r.w l := by
  by_cases h : across G Γ j.1 j.2
  · rw [source,owners,ite_eq_left h,ite_eq_left h]
    exact r.exactSize _ (Nat.le_of_lt_succ j.1.isLt) _
  simp [source,owners,h,size,SliceFront.physicalMass,SliceFront.extra]

private theorem no_later (r : Run G ι γ X δ C S K m) (Z : Stops G γ Γ)
    {j i : Edge G} (h : j.1.val < i.1.val) {l : ι}
    (hj : l ∈ owners r Γ j) (hi : l ∈ owners r Γ i) : False := by
  obtain ⟨hj',hj,_⟩ := owns hj
  obtain ⟨hi',hi,_⟩ := owns hi
  obtain ⟨hb,_,hp⟩ := r.mem_occ.mp hj
  obtain ⟨_,hd,hp'⟩ := r.mem_occ.mp hi
  have hs := Nat.le_of_lt_succ i.1.isLt
  have H (n : ℕ) (hn : j.1.val+1 ≤ n) (hni : n ≤ i.1.val) :
      G.t n ≤ Γ (G.position n (G.t n) (r.tr.order.pos n l)) := by
    induction hni using Nat.decreasingInduction with
    | self =>
      rw [hp']
      simpa only [FrontHistory.position,dite_eq_left i.2.isLt] using hi'.1
    | of_succ n hni ih =>
      have hy := ih (by omega)
      rw [r.follow (by omega) _ (by omega) (by omega)] at hy
      have hv := r.valid n (by omega) l (by omega) (by omega)
      simp only [FrontHistory.position,dite_eq_left hv] at hy ⊢
      exact (Z.late n (by omega) ⟨_,hv⟩ hy).1
  have H' := H (j.1.val+1) le_rfl h
  rw [r.follow (by omega) _ hb (by omega),hp] at H'
  exact hj'.2 ⟨h.trans_le hs,by simpa only [FrontHistory.position,dite_eq_left j.2.isLt] using H'⟩

theorem owners_once (r : Run G ι γ X δ C S K m) (Z : Stops G γ Γ) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Edge G))) (owners r Γ) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun l hi hj => ?_
  rcases lt_trichotomy i.1.val j.1.val with h|h|h
  · exact no_later r Z h hi hj
  · obtain ⟨⟨i,hi'⟩,a⟩ := i
    obtain ⟨⟨j,hj'⟩,b⟩ := j
    change i = j at h
    subst j
    have hp : r.tr.order.pos i l = a.val := (r.mem_occ.mp (owns hi).2.1).2.2
    have hq : r.tr.order.pos i l = b.val := (r.mem_occ.mp (owns hj).2.1).2.2
    have he : a = b := Fin.ext (hp.symm.trans hq)
    subst b
    exact hij rfl
  · exact no_later r Z h hj hi

theorem selected_cost (r : Run G ι γ X δ C S K m) (Z : Stops G γ Γ)
    (F : Edge G → ℝ) (P : ι → Prop) [DecidablePred P]
    (hb : ∀ j, F j ≠ 0 → F j ≤ size (source G Γ j))
    (hp : ∀ j, F j ≠ 0 → ∀ l ∈ owners r Γ j, P l) :
    (∑ j, F j) ≤ ∑ l with P l, r.w l := by
  let O (j : Edge G) := (owners r Γ j).filter P
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Edge G))) O :=
    fun i hi j hj hij => (owners_once r Z hi hj hij).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  calc
    _ ≤ ∑ j, ∑ l ∈ O j, r.w l := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : F j = 0
      · rw [h]
        exact Finset.sum_nonneg fun _ _ => r.nonneg _
      unfold O
      rw [Finset.filter_true_of_mem (hp j h),← owners_mass]
      exact hb j h
    _ ≤ _ := by
      rw [← Finset.sum_biUnion hd]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => r.nonneg _)
      intro l hl
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩

end Glass.Evolution12.Run.Graph
