import Initial12

namespace Glass.New12.Trace
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (t : Trace ι N)

omit [Fintype ι] [DecidableEq ι] in
theorem common_site {i j : ι} (hb : t.birth i = t.birth j)
    (hs : t.start i = t.start j) (n : ℕ) :
    site t.s t.birth t.start n i = site t.s t.birth t.start n j := by
  induction n with
  | zero => exact hs
  | succ n ih => simp only [site,hb,hs,ih]

/-- Partitions of one portion may have arbitrarily many pieces. Compress
by birth time, site and rank, retaining the longest-lived piece. -/
theorem compress (g : ι → ℕ) (d B : ℕ) (offset : ℕ → ℕ)
    (slots : ∀ i, g i ≤ d → t.start i ∈ Set.Ico (offset (t.birth i)) (offset (t.birth i)+B)) :
    ∃ P : Finset ι,
      (∀ i ∈ P, g i ≤ d) ∧
      (∀ k, (P.filter (fun i => t.birth i = k)).card ≤ B*(d+1)) ∧
      ∀ n j, ∀ i ∈ occupants t.s t.birth t.death t.start n j, g i ≤ d →
        ∃ l ∈ occupants t.s t.birth t.death t.start n j, l ∈ P ∧ g l = g i := by
  classical
  rcases isEmpty_or_nonempty ι with h|h
  · exact ⟨∅,by simp,by simp,fun _ _ i => isEmptyElim i⟩
  let key (i : ι) := (t.birth i,t.start i,g i)
  let fiber (i : ι) := univ.filter fun j => key j = key i
  have ne (i : ι) : (fiber i).Nonempty := ⟨i,by simp [fiber]⟩
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice (fun i => exists_max_image (fiber i) t.death (ne i))
  have hk (i) : key (r i) = key i := (mem_filter.mp (hr i).1).2
  let S := univ.filter fun i => g i ≤ d
  let P := S.image r
  -- Choose a single representative even when deaths tie.
  have sel : ∀ z ∈ P.image key, ∃ i ∈ P, key i = z := by
    intro z hz
    exact mem_image.mp hz
  choose! pick hp using sel
  let Q := (P.image key).image pick
  have aux {i} (hi : i ∈ Q) : i ∈ P ∧ pick (key i) = i := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact ⟨(hp z hz).1,congrArg pick (hp z hz).2⟩
  have low {i} (hi : i ∈ Q) : g i ≤ d := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (aux hi).1
    rw [show g (r x) = g x from congrArg (fun z => z.2.2) (hk x)]
    exact (mem_filter.mp hx).2
  refine ⟨Q,fun _ hi => low hi,?_,?_⟩
  · intro k
    let A := Q.filter fun i => t.birth i = k
    let f (i : ι) := (t.start i - offset k,g i)
    suffices A.card ≤ ((range B) ×ˢ (range (d+1))).card by simpa using this
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨hq,hb⟩ := mem_filter.mp hi
      obtain ⟨lo,hs⟩ := slots i (low hq)
      rw [hb] at hs lo
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp [f]; omega),
        mem_range.mpr (Nat.lt_succ_of_le (low hq))⟩
    · intro i hi j hj he
      obtain ⟨qi,bi⟩ := mem_filter.mp hi
      obtain ⟨qj,bj⟩ := mem_filter.mp hj
      have si := (slots i (low qi)).1
      have sj := (slots j (low qj)).1
      rw [bi] at si
      rw [bj] at sj
      simp only [f,Prod.mk.injEq] at he
      have e : key i = key j := by simp only [key,Prod.mk.injEq]; exact ⟨bi.trans bj.symm,by omega,he.2⟩
      exact (aux qi).2.symm.trans ((congrArg pick e).trans (aux qj).2)
  · intro n j i hi hd
    have hz : key i ∈ P.image key :=
      mem_image.mpr ⟨r i,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩,hk i⟩
    obtain ⟨hP,he⟩ := hp _ hz
    obtain ⟨x,_,hx⟩ := mem_image.mp hP
    have hix : i ∈ fiber x := mem_filter.mpr ⟨mem_univ _,he.symm.trans (hx ▸ hk x)⟩
    have hh := (hr x).2 i hix
    rw [hx] at hh
    simp only [key,Prod.mk.injEq] at he
    obtain ⟨hb,hl,hs⟩ := (mem_filter.mp hi).2
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,he.1.trans_le hb,hl.trans_le hh,
      (t.common_site he.1 he.2.1 n).trans hs⟩,mem_image_of_mem pick hz,he.2.2⟩

end Glass.New12.Trace

namespace Glass.New12.Trace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (t : Trace ι N)

theorem cutoff_of_sites (g : ι → ℕ) (d B : ℕ) (offset : ℕ → ℕ)
    (slots : ∀ i, g i ≤ d → t.start i ∈ Set.Ico (offset (t.birth i)) (offset (t.birth i)+B))
    (born : ∀ i, t.birth i ≤ N)
    (parents : ∀ k < N, ∀ i, t.birth i = k+1 → g i ≤ d →
      (∃ l ∈ t.L k, g l < g i) ∧ (∃ j ∈ t.R k, g j < g i))
    (active : ∀ k < N, (∃ l ∈ t.L k, g l ≤ d) ∧ (∃ j ∈ t.R k, g j ≤ d)) :
    t.Cutoff (B*(d+1)) (B*(d+1)) d := by
  obtain ⟨P,hg,hcard,rep⟩ := t.compress g d B offset slots
  refine ⟨P,g,hcard 0,?_,fun k _ => hcard (k+1),?_⟩
  · intro i hi hn
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hkn : k < N := by have := born i; omega
    have hd := hg i hi
    obtain ⟨⟨l,hl,gl⟩,⟨r,hr,gr⟩⟩ := parents k hkn i hk hd
    obtain ⟨a,ha,pa,ea⟩ := rep k _ l hl (gl.le.trans hd)
    obtain ⟨b,hb,pb,eb⟩ := rep k _ r hr (gr.le.trans hd)
    exact ⟨k,hkn,hk,⟨a,ha,pa,ea.trans_lt gl⟩,b,hb,pb,eb.trans_lt gr⟩
  · intro k hk
    obtain ⟨⟨l,hl,gl⟩,⟨r,hr,gr⟩⟩ := active k hk
    obtain ⟨a,ha,pa,_⟩ := rep k _ l hl gl
    obtain ⟨b,hb,pb,_⟩ := rep k _ r hr gr
    exact ⟨⟨a,ha,pa,hg a pa⟩,b,hb,pb,hg b pb⟩

end Glass.New12.Trace


namespace Glass.Evolution12.Run
open New12
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : FrontHistory}
  {γ X δ C S : ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ}
  (r : Run G ι γ X δ C S K m)

/-- A front larger than its high-order tail carries a low-order
representative. There is no lower bound on the size of a label. -/
theorem low_piece (g : ι → ℕ) (d : ℕ) {k : ℕ} (hk : k ≤ G.N) (j : Fin (G.b k).m)
    (tail : (∑ i ∈ (r.occ k j.val).filter (fun i => d < g i), r.w i) <
      size ((G.b k).f j)) :
    ∃ i ∈ r.occ k j.val, g i ≤ d := by
  by_contra! h
  have e : (r.occ k j.val).filter (fun i => d < g i) = r.occ k j.val :=
    Finset.filter_true_of_mem h
  rw [e,r.exactSize k hk j] at tail
  exact (lt_irrefl _ tail)

/-- The slot hypothesis involves only outgoing fronts in the local fan.
Rank is allowed to differ from mass generation, e.g. at auxiliary crossings. -/
structure LocalCount (B d : ℕ) where
  rank : ι → ℕ
  initial : (G.b 0).m ≤ B
  origin : ∀ i, r.tr.birth i = 0 → rank i ≤ d → 0 < r.tr.death i
  width : ∀ k < G.N, (r.tr.s k).w ≤ B
  newSite : ∀ k < G.N, ∀ i, r.tr.birth i = k+1 → rank i ≤ d →
    r.tr.start i ∈ Set.Ico (r.tr.s k).k ((r.tr.s k).k+(r.tr.s k).w)
  descent : ∀ k < G.N, ∀ i, r.tr.birth i = k+1 → rank i ≤ d →
    (∃ l ∈ r.tr.L k, rank l < rank i) ∧ (∃ j ∈ r.tr.R k, rank j < rank i)
  pair : ∀ k < G.N, (r.tr.s k).k+1 < (G.b k).m
  strict : ∀ k < G.N, ∀ j : Fin (G.b k).m,
    j.val = (r.tr.s k).k ∨ j.val = (r.tr.s k).k+1 →
    (∑ i ∈ (r.occ k j.val).filter (fun i => d < rank i), r.w i) <
      size ((G.b k).f j)

theorem LocalCount.cutoff {B d : ℕ} (h : r.LocalCount B d) :
    r.tr.Cutoff (B*(d+1)) (B*(d+1)) d := by
  let offset : ℕ → ℕ := fun n => if n = 0 then 0 else (r.tr.s (n-1)).k
  refine r.tr.cutoff_of_sites h.rank d B offset ?_ r.born h.descent ?_
  · intro i hi
    cases e : r.tr.birth i with
    | zero =>
      have v := r.valid 0 (Nat.zero_le _) i e.le (h.origin i e hi)
      change r.tr.start i < (G.b 0).m at v
      exact ⟨Nat.zero_le _,by simpa [offset] using v.trans_le h.initial⟩
    | succ k =>
      have hk : k < G.N := by have := r.born i; omega
      obtain ⟨a,b⟩ := h.newSite k hk i e hi
      simpa [offset] using And.intro a (b.trans_le (Nat.add_le_add_left (h.width k hk) _))
  · intro k hk
    have hv := h.pair k hk
    let l : Fin (G.b k).m := ⟨(r.tr.s k).k,by omega⟩
    let j : Fin (G.b k).m := ⟨(r.tr.s k).k+1,hv⟩
    exact ⟨r.low_piece h.rank d hk.le l (h.strict k hk l (.inl rfl)),
      r.low_piece h.rank d hk.le j (h.strict k hk j (.inr rfl))⟩

end Glass.Evolution12.Run
namespace Glass.Evolution12.Run
open New12
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : FrontHistory}
  {γ X δ C S : ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ}
  (r : Run G ι γ X δ C S K m)

theorem large_front (d : ℕ) {k : ℕ} (hk : k ≤ G.N) (j : Fin (G.b k).m)
    (large : (1/2:ℝ)^(d+1) * r.total < size ((G.b k).f j)) :
    ∃ i ∈ r.occ k j.val, r.gen i ≤ d := by
  have bound := (r.tr.order.cutoff_mass r.w r.gen r.nonneg r.coeff r.small
    r.born r.zero r.cost r.growth).2 (d+1)
  refine r.low_piece r.gen d hk j (lt_of_le_of_lt (le_trans ?_ bound) large)
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => r.nonneg i)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩

end Glass.Evolution12.Run

namespace Glass.Initial12
open Evolution12
attribute [local instance] Trial.fi Trial.de

theorem continue_of_local {γ δ M A V D e : ℝ} {m B d : ℕ}
    {K : Set (ℝ × ℝ × ℝ)} {g : Profile}
    {u : Trial γ 4 δ M 2 A V D K m g e}
    (ok : Trial γ 4 δ M 2 A V D K m g e → Prop) (init : ok u)
    (localRows : ∀ v, ok v → 0 < v.G.N → Nonempty (v.r.LocalCount B d))
    (step : ∀ v, ok v → v.G.t (v.G.N+1) < 8 → ∃ w, ok w ∧ w.G.N = v.G.N+1) :
    Continue u := by
  refine ⟨B*(d+1),B*(d+1),d,ok,init,?_,step⟩
  intro v hv hn
  obtain ⟨h⟩ := localRows v hv hn
  exact h.cutoff v.r

end Glass.Initial12
