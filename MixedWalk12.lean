import MixedLocal12
import WholeLine12

/-! Propagation over two independent histories. The induction on the
sum of the two row indices also covers simultaneous and zero-time
events. Crossing times between the histories need not be inserted. -/
noncomputable section
open Set MeasureTheory Real
namespace Glass.MixedGrid12
open Evolution12
variable {G H : FrontHistory} {γ M T δ B S : ℝ} {K : Set (ℝ × ℝ × ℝ)}
    {U V : Path}

def span (G : FrontHistory) (k : ℕ) := Icc (G.t k) (G.t (k+1))

theorem pair_induction {p : ℕ → ℕ → ℝ → ℝ}
    (hg : MonotoneOn G.t (Iic (G.N+1))) (hh : MonotoneOn H.t (Iic (H.N+1)))
    (hg₀ : G.t 0 = 0) (hh₀ : H.t 0 = 0)
    (left : ∀ i < G.N, ∀ j ≤ H.N, G.t (i+1) ∈ span H j →
      p (i+1) j (G.t (i+1)) ≤ p i j (G.t (i+1)))
    (right : ∀ i ≤ G.N, ∀ j < H.N, H.t (j+1) ∈ span G i →
      p i (j+1) (H.t (j+1)) ≤ p i j (H.t (j+1)))
    (flow : ∀ i ≤ G.N, ∀ j ≤ H.N, ∀ s ∈ span G i ∩ span H j,
      ∀ t ∈ span G i ∩ span H j, s ≤ t → p i j t ≤ p i j s + T*(t-s)) :
    ∀ i ≤ G.N, ∀ j ≤ H.N, ∀ t ∈ span G i ∩ span H j,
      p i j t ≤ p 0 0 0 + T*t := by
  have go (n : ℕ) : ∀ i ≤ G.N, ∀ j ≤ H.N, i+j ≤ n →
      ∀ t ∈ span G i ∩ span H j, p i j t ≤ p 0 0 0 + T*t := by
    induction n with
    | zero =>
      intro i hi j hj hn t ht
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      have h₁ : 0 ∈ span G 0 := by
        rw [← hg₀]; exact ⟨le_rfl,hg (Nat.zero_le _) (Nat.succ_le_succ hi) (Nat.zero_le _)⟩
      have h₂ : 0 ∈ span H 0 := by
        rw [← hh₀]; exact ⟨le_rfl,hh (Nat.zero_le _) (Nat.succ_le_succ hj) (Nat.zero_le _)⟩
      simpa using flow 0 hi 0 hj 0 ⟨h₁,h₂⟩ t ht (hg₀.ge.trans ht.1.1)
    | succ n ih =>
      intro i hi j hj hn t ht
      by_cases h : i+j ≤ n
      · exact ih i hi j hj h t ht
      let s := max (G.t i) (H.t j)
      have hs : s ≤ t := max_le ht.1.1 ht.2.1
      have hmem : s ∈ span G i ∩ span H j :=
        ⟨⟨le_max_left _ _,hs.trans ht.1.2⟩,⟨le_max_right _ _,hs.trans ht.2.2⟩⟩
      have start : p i j s ≤ p 0 0 0 + T*s := by
        by_cases h₁ : i ≠ 0 ∧ H.t j ≤ G.t i
        · obtain ⟨hi',hle⟩ := h₁
          obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi'
          have he : s = G.t (i+1) := max_eq_left hle
          rw [he] at hmem ⊢
          have hgi : G.t (i+1) ∈ span G i :=
            ⟨hg (show i ≤ G.N+1 by omega) (show i+1 ≤ G.N+1 by omega) (Nat.le_succ _),le_rfl⟩
          exact (left i hi j hj hmem.2).trans (ih i (by omega) j hj (by omega) _ ⟨hgi,hmem.2⟩)
        have hle : G.t i ≤ H.t j := by
          by_cases hz : i = 0
          · rw [hz,hg₀,← hh₀]
            exact hh (Nat.zero_le _) (show j ≤ H.N+1 by omega) (Nat.zero_le _)
          exact le_of_not_ge (fun he => h₁ ⟨hz,he⟩)
        have hj' : j ≠ 0 := by
          intro hz
          apply h₁
          refine ⟨by omega,?_⟩
          rw [hz,hh₀,← hg₀]
          exact hg (Nat.zero_le _) (show i ≤ G.N+1 by omega) (Nat.zero_le _)
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj'
        have he : s = H.t (j+1) := max_eq_right hle
        rw [he] at hmem ⊢
        have hhj : H.t (j+1) ∈ span H j :=
          ⟨hh (show j ≤ H.N+1 by omega) (show j+1 ≤ H.N+1 by omega) (Nat.le_succ _),le_rfl⟩
        exact (right i hi j hj hmem.1).trans (ih i hi j (by omega) (by omega) _ ⟨hmem.1,hhj⟩)
      exact (flow i hi j hj s hmem t ht hs).trans
        ((add_le_add_left start _).trans_eq (by ring))
  exact fun i hi j hj => go (i+j) i hi j hj le_rfl

def distTable (γ : ℝ) (a b : SlabData) (i j : ℕ) :=
  ‖slabState γ a i - slabState γ b j‖

structure Plan (γ M T : ℝ) (G H : FrontHistory) where
  weight : ℕ → ℕ → ℕ → ℕ → ℝ
  bound : ∀ i ≤ G.N, ∀ j ≤ H.N, ∀ k ≤ (G.b i).m, ∀ q ≤ (H.b j).m,
    distTable γ (G.b i) (H.b j) k q ≤ weight i j k q ∧
    weight i j k q ≤ M * distTable γ (G.b i) (H.b j) k q
  stepX : ∀ i < G.N, ∀ j ≤ H.N, G.t (i+1) ∈ span H j →
    cost (G.b (i+1)) (H.b j) (weight (i+1) j) (G.t (i+1)) ≤
      cost (G.b i) (H.b j) (weight i j) (G.t (i+1))
  stepY : ∀ i ≤ G.N, ∀ j < H.N, H.t (j+1) ∈ span G i →
    cost (G.b i) (H.b (j+1)) (weight i (j+1)) (H.t (j+1)) ≤
      cost (G.b i) (H.b j) (weight i j) (H.t (j+1))
  rate_le : ∀ i ≤ G.N, ∀ j ≤ H.N, ∀ t ∈ Ico (G.t i) (G.t (i+1)) ∩ Ico (H.t j) (H.t (j+1)),
    localRate (G.b i) (H.b j) (weight i j) t ≤ T

theorem rank_le {n : ℕ} (x : Fin n → ℝ) (z : ℝ) : rank x z ≤ n := by
  simpa [rank] using Finset.card_le_card
    (Finset.filter_subset (fun i => x i ≤ z) Finset.univ)

variable {δ' B' D D' : ℝ}
  (p : Plan γ M T G H)
  (hg : G.Evolves γ δ D B 2 K (reference γ) U)
  (hh : H.Evolves γ δ' D' B' 2 K (reference γ) V)

include p hg hh in
theorem Plan.sandwich (i : ℕ) (hi : i ≤ G.N) (j : ℕ) (hj : j ≤ H.N)
    (t : ℝ) (ht : t ∈ span G i ∩ span H j) :
    whole (U t) (V t) ≤ cost (G.b i) (H.b j) (p.weight i j) t ∧
    cost (G.b i) (H.b j) (p.weight i j) t ≤ M * whole (U t) (V t) := by
  obtain ⟨h₁,_,_,_,h₂,h₃,_,_⟩ := hg.2.2.2.2 i hi
  obtain ⟨h₄,_,_,_,h₅,h₆,_,_⟩ := hh.2.2.2.2 j hj
  obtain ⟨ha,hU⟩ := h₁ t ht.1
  obtain ⟨hb,hV⟩ := h₄ t ht.2
  let a := G.b i
  let b := H.b j
  let d := distTable γ a b
  have hd₀ : d 0 0 = 0 := by unfold d distTable a b; rw [h₂,h₅,sub_self,norm_zero]
  have hd' : d a.m b.m = 0 := by
    have hu : slabState γ a a.m = slabState γ a 0 := congrArg (rowGas γ) h₃
    have hv : slabState γ b b.m = slabState γ b 0 := congrArg (rowGas γ) h₆
    unfold d distTable
    rw [hu,hv]
    exact hd₀
  have hz (k q : ℕ) (hk : k ≤ a.m) (hq : q ≤ b.m) (he : d k q = 0) :
      p.weight i j k q = 0 := by
    have h : d k q ≤ p.weight i j k q ∧ p.weight i j k q ≤ M*d k q :=
      p.bound i hi j hj k hk q hq
    rw [he,mul_zero] at h
    exact h.2.antisymm h.1
  obtain ⟨hw,he⟩ := table_integral ha hb
    (hz 0 0 (Nat.zero_le _) (Nat.zero_le _) hd₀) (hz _ _ le_rfl le_rfl hd')
  have hd := (table_integral ha hb hd₀ hd').1
  rw [hU,hV,cost,← he]
  refine ⟨integral_mono hd hw (fun z => (p.bound i hi j hj _ (rank_le _ z) _ (rank_le _ z)).1),?_⟩
  rw [whole,← integral_const_mul]
  exact integral_mono hw (hd.const_mul M) (fun z =>
    (p.bound i hi j hj _ (rank_le _ z) _ (rank_le _ z)).2)

include p hg hh in
theorem Plan.compare (t : ℝ) (ht : t ∈ Icc (0:ℝ) 8) :
    whole (U t) (V t) ≤ M * whole (U 0) (V 0) + T*t := by
  let f := fun i j => cost (G.b i) (H.b j) (p.weight i j)
  have flow (i : ℕ) (hi : i ≤ G.N) (j : ℕ) (hj : j ≤ H.N)
      (s : ℝ) (hs : s ∈ span G i ∩ span H j)
      (u : ℝ) (hu : u ∈ span G i ∩ span H j) (hsu : s ≤ u) :
      f i j u ≤ f i j s + T*(u-s) := by
    have ha (r : ℝ) (hr : r ∈ Icc s u) :=
      ((hg.2.2.2.2 i hi).1 r ⟨hs.1.1.trans hr.1,hr.2.trans hu.1.2⟩).1
    have hb (r : ℝ) (hr : r ∈ Icc s u) :=
      ((hh.2.2.2.2 j hj).1 r ⟨hs.2.1.trans hr.1,hr.2.trans hu.2.2⟩).1
    exact local_growth hsu ha hb (fun r hr =>
      p.rate_le i hi j hj r ⟨⟨hs.1.1.trans hr.1,hr.2.trans_le hu.1.2⟩,
        ⟨hs.2.1.trans hr.1,hr.2.trans_le hu.2.2⟩⟩)
  have h₀ : 0 ∈ span G 0 := by
    rw [← hg.2.2.1]
    exact ⟨le_rfl,hg.2.1 (Nat.zero_le _) (show 0+1 ≤ G.N+1 by omega) (Nat.zero_le _)⟩
  have h₁ : 0 ∈ span H 0 := by
    rw [← hh.2.2.1]
    exact ⟨le_rfl,hh.2.1 (Nat.zero_le _) (show 0+1 ≤ H.N+1 by omega) (Nat.zero_le _)⟩
  obtain ⟨i,hi,hg'⟩ := hg.cover t ht
  obtain ⟨j,hj,hh'⟩ := hh.cover t ht
  have hx := pair_induction (p := f) hg.2.1 hh.2.1 hg.2.2.1 hh.2.2.1
    p.stepX p.stepY flow i hi j hj t ⟨hg',hh'⟩
  exact ((p.sandwich hg hh i hi j hj t ⟨hg',hh'⟩).1.trans hx).trans
    (add_le_add_left (p.sandwich hg hh 0 (Nat.zero_le _) 0 (Nat.zero_le _) 0 ⟨h₀,h₁⟩).2 _)

end Glass.MixedGrid12
