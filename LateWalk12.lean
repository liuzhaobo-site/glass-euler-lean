import MixedWalk12

/-! Independent clock origins for the two histories.  The first
overlap may be strictly inside both histories and may be an event. -/
noncomputable section
open Set MeasureTheory Real
namespace Glass.MixedGrid12
open Evolution12
variable {G H : FrontHistory} {γ M T δ B S : ℝ} {K : Set (ℝ × ℝ × ℝ)}
    {U V : Path}

theorem late_induction {p : ℕ → ℕ → ℝ → ℝ} {D : ℝ}
    (hg : MonotoneOn G.t (Iic (G.N+1))) (hh : MonotoneOn H.t (Iic (H.N+1)))
    (hg₀ : G.t 0 ≤ 0) (hh₀ : H.t 0 ≤ 0)
    (initial : ∀ i ≤ G.N, ∀ j ≤ H.N, 0 ∈ span G i ∩ span H j → p i j 0 ≤ D)
    (left : ∀ i < G.N, ∀ j ≤ H.N, G.t (i+1) ∈ span H j →
      p (i+1) j (G.t (i+1)) ≤ p i j (G.t (i+1)))
    (right : ∀ i ≤ G.N, ∀ j < H.N, H.t (j+1) ∈ span G i →
      p i (j+1) (H.t (j+1)) ≤ p i j (H.t (j+1)))
    (flow : ∀ i ≤ G.N, ∀ j ≤ H.N, ∀ s ∈ span G i ∩ span H j,
      ∀ t ∈ span G i ∩ span H j, s ≤ t → p i j t ≤ p i j s + T*(t-s)) :
    ∀ i ≤ G.N, ∀ j ≤ H.N, ∀ t ∈ span G i ∩ span H j, 0 ≤ t →
      p i j t ≤ D + T*t := by
  have go (n : ℕ) : ∀ i ≤ G.N, ∀ j ≤ H.N, i+j < n →
      ∀ t ∈ span G i ∩ span H j, 0 ≤ t → p i j t ≤ D + T*t := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi j hj hn t ht ht₀
      let s := max (G.t i) (H.t j)
      have hs : s ≤ t := max_le ht.1.1 ht.2.1
      by_cases h : s ≤ 0
      · have hmem : 0 ∈ span G i ∩ span H j :=
          ⟨⟨(le_max_left _ _).trans h,ht₀.trans ht.1.2⟩,⟨(le_max_right _ _).trans h,ht₀.trans ht.2.2⟩⟩
        exact (flow i hi j hj 0 hmem t ht ht₀).trans
          ((add_le_add_left (initial i hi j hj hmem) _).trans_eq (by ring))
      have hp := lt_of_not_ge h
      have hmem : s ∈ span G i ∩ span H j :=
        ⟨⟨le_max_left _ _,hs.trans ht.1.2⟩,⟨le_max_right _ _,hs.trans ht.2.2⟩⟩
      have start : p i j s ≤ D + T*s := by
        rcases le_total (H.t j) (G.t i) with hle|hle
        · have hi' : i ≠ 0 := by
            rintro rfl
            exact h (max_le hg₀ (hle.trans hg₀))
          obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi'
          have he : s = G.t (i+1) := max_eq_left hle
          rw [he] at hmem hp ⊢
          have hgi : G.t (i+1) ∈ span G i :=
            ⟨hg (show i ≤ G.N+1 by omega) (show i+1 ≤ G.N+1 by omega) (Nat.le_succ _),le_rfl⟩
          exact (left i hi j hj hmem.2).trans (ih i (by omega) j hj (by omega) _ ⟨hgi,hmem.2⟩ hp.le)
        have hj' : j ≠ 0 := by
          rintro rfl
          exact h (max_le (hle.trans hh₀) hh₀)
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj'
        have he : s = H.t (j+1) := max_eq_right hle
        rw [he] at hmem hp ⊢
        have hhj : H.t (j+1) ∈ span H j :=
          ⟨hh (show j ≤ H.N+1 by omega) (show j+1 ≤ H.N+1 by omega) (Nat.le_succ _),le_rfl⟩
        exact (right i hi j hj hmem.1).trans (ih i hi j (by omega) (by omega) _ ⟨hmem.1,hhj⟩ hp.le)
      exact (flow i hi j hj s hmem t ht hs).trans
        ((add_le_add_left start _).trans_eq (by ring))
  exact fun i hi j hj => go (i+j+1) i hi j hj (Nat.lt_succ_self _)

structure Faces (γ : ℝ) (G : FrontHistory) (U : Path) : Prop where
  mono : MonotoneOn G.t (Iic (G.N+1))
  start : G.t 0 ≤ 0
  row : ∀ k ≤ G.N, ∀ t ∈ span G k,
    Monotone (slabPos (G.b k) t) ∧ U t = slabProfile γ (G.b k) t
  tail : ∀ k ≤ G.N, slabState γ (G.b k) 0 = reference γ ∧ (G.b k).p (G.b k).m = (G.b k).p 0

variable (p : Plan γ M T G H) (hg : Faces γ G U) (hh : Faces γ H V)

include p hg hh in
theorem Plan.squeeze (i : ℕ) (hi : i ≤ G.N) (j : ℕ) (hj : j ≤ H.N)
    (t : ℝ) (ht : t ∈ span G i ∩ span H j) :
    whole (U t) (V t) ≤ cost (G.b i) (H.b j) (p.weight i j) t ∧
    cost (G.b i) (H.b j) (p.weight i j) t ≤ M * whole (U t) (V t) := by
  obtain ⟨h₂,h₃⟩ := hg.tail i hi
  obtain ⟨h₅,h₆⟩ := hh.tail j hj
  have h₁ := hg.row i hi
  have h₄ := hh.row j hj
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
theorem Plan.late (i : ℕ) (hi : i ≤ G.N) (j : ℕ) (hj : j ≤ H.N)
    (t : ℝ) (ht : t ∈ span G i ∩ span H j) (ht₀ : 0 ≤ t) :
    whole (U t) (V t) ≤ M * whole (U 0) (V 0) + T*t := by
  let f := fun i j => cost (G.b i) (H.b j) (p.weight i j)
  have flow (i : ℕ) (hi : i ≤ G.N) (j : ℕ) (hj : j ≤ H.N)
      (s : ℝ) (hs : s ∈ span G i ∩ span H j)
      (u : ℝ) (hu : u ∈ span G i ∩ span H j) (hsu : s ≤ u) :
      f i j u ≤ f i j s + T*(u-s) := by
    have ha (r : ℝ) (hr : r ∈ Icc s u) :=
      (hg.row i hi r ⟨hs.1.1.trans hr.1,hr.2.trans hu.1.2⟩).1
    have hb (r : ℝ) (hr : r ∈ Icc s u) :=
      (hh.row j hj r ⟨hs.2.1.trans hr.1,hr.2.trans hu.2.2⟩).1
    exact local_growth hsu ha hb (fun r hr =>
      p.rate_le i hi j hj r ⟨⟨hs.1.1.trans hr.1,hr.2.trans_le hu.1.2⟩,
        ⟨hs.2.1.trans hr.1,hr.2.trans_le hu.2.2⟩⟩)
  exact (p.squeeze hg hh i hi j hj t ht).1.trans (late_induction (p := f) hg.mono hh.mono
    hg.start hh.start (fun i hi j hj hm => (p.squeeze hg hh i hi j hj 0 hm).2)
    p.stepX p.stepY flow i hi j hj t ht ht₀)

end Glass.MixedGrid12
