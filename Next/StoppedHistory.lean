import Next.FrontHistory
import Next.ScaledTail

open Set MeasureTheory
namespace Glass.FrontHistory

variable {G : FrontHistory} {γ δ M B S L : ℝ} {K : Set (ℝ × ℝ × ℝ)}
    {p : State} {F : Path} {n : ℕ} {u : ℝ}

theorem Evolves.cut (h : G.Evolves γ δ M B S K p F) (hn : n ≤ G.N)
    (hu : u ∈ Icc (G.t n) (G.t (n+1))) {k : ℕ} (hk : k < n+1) :
    min (G.t k) u ∈ Icc (G.t k) (G.t (k+1)) ∧
    min (G.t (k+1)) u ∈ Icc (G.t k) (G.t (k+1)) ∧
    min (G.t k) u ≤ min (G.t (k+1)) u := by
  have ht := h.2.1
  have h₁ : G.t k ≤ G.t n := ht (by change k ≤ _; omega) (by change n ≤ _; omega)
    (Nat.le_of_lt_succ hk)
  have h₂ : G.t k ≤ G.t (k+1) := ht (by change k ≤ _; omega)
    (by change k+1 ≤ _; omega) (Nat.le_succ _)
  rw [min_eq_left (h₁.trans hu.1)]
  exact ⟨⟨le_rfl,h₂⟩,⟨le_min h₂ (h₁.trans hu.1),min_le_left _ _⟩,le_min h₂ (h₁.trans hu.1)⟩

theorem Evolves.tail (h : G.Evolves γ δ M B S K p F) (hg : 1 < γ) (hL : 0 < L)
    {k : ℕ} (hk : k ≤ G.N) {v : ℝ} (hv : v ∈ Icc (G.t k) (G.t (k+1))) :
    (fun z => entropy γ (F v (L*z)) - entropy γ p) =ᵐ[volume]
      entropyTail γ (fun i => slabPos (G.b k) v i / L) (G.b k).f := by
  obtain ⟨hm,hf,_,_,hp,ht,_⟩ := h.2.2.2.2 k hk
  filter_upwards with z
  rw [scaled_tail hg hL (hm v hv).1 hf ht,hp,(hm v hv).2]

theorem Evolves.valid (h : G.Evolves γ δ M B S K p F) (hg : 1 < γ) (hL : 0 < L)
    (hn : n ≤ G.N) (hu : u ∈ Icc (G.t n) (G.t (n+1))) (ht : u ∈ Icc 0 8) :
    (G.stopped γ L p F n u).Valid γ 8 (S/L) B := by
  have hf (k : ℕ) (hk : k < n+1) (i : Fin (G.b k).m) :=
    scaled_flight (G.b k) i hL (h.cut hn hu hk).2.2
      ((h.2.2.2.2 k (by omega)).2.2.2.2.2.2.1 i)
      ((h.2.2.2.2 k (by omega)).2.2.2.2.2.2.2 i)
  unfold EntropyRows.Valid
  simp only [stopped]
  refine ⟨?_,?_,fun k hk i => (hf k hk i).1,?_,?_,?_,fun k hk i => (hf k hk i).2⟩
  · intro i hi j hj hij
    exact min_le_min (h.2.1 (Nat.le_trans hi (Nat.succ_le_succ hn))
      (Nat.le_trans hj (Nat.succ_le_succ hn)) hij) le_rfl
  · rw [h.2.2.1,min_eq_left ht.1,sub_zero]
    exact (min_le_right _ _).trans ht.2
  · intro k hk
    exact h.tail hg hL (k := k) (by omega) (h.cut hn hu hk).1
  · intro k hk
    exact h.tail hg hL (k := k) (by omega) (h.cut hn hu hk).2.1
  · intro k hk
    exact (h.2.2.2.2 k (by omega)).2.2.2.1

theorem Evolves.change (h : G.Evolves γ δ M B S K p F)
    (hu : u ∈ Icc (G.t n) (G.t (n+1))) (ht : u ∈ Icc 0 8) :
    ∀ᵐ y ∂dx 1, (G.stopped γ L p F n u).changeS y =
      entropy γ (F u (L*y)) - entropy γ (F 0 (L*y)) := by
  filter_upwards with y
  simp only [EntropyRows.changeS,stopped,h.2.2.1,min_eq_left ht.1,min_eq_right hu.2]
  ring

end Glass.FrontHistory
