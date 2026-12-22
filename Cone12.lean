import Pick12
noncomputable section
namespace Glass.Walk12.Chain.Base
open New12 Initial12 Evolution12 Interaction12 Finset
variable {γ δ ε C X : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}
    (h : x.Base γ δ ε C X K B)

def path (i : h.book.Key) (k : ℕ) (t : ℝ) := x.G.position k t (h.labels.loc k i)

theorem cone (i : h.book.Key) (hb : h.labels.birth i = 0) (hf : h.labels.kind i = 2)
    (k : ℕ) (hk : k ≤ x.n) (hp : 0 < h.labels.weight i k) {t : ℝ} (ht : x.t k ≤ t) :
    h.path i k t ∈ Set.Icc (h.path i 0 0 + 3/4*t) (h.path i 0 0 + 5/4*t) := by
  have fly (l : ℕ) (hl : l ≤ x.n) (hp' : 0 < h.labels.weight i l)
      (hs : h.path i l (x.t l) ∈ Set.Icc (h.path i 0 0 + 3/4*x.t l) (h.path i 0 0 + 5/4*x.t l))
      (s : ℝ) (hu : x.t l ≤ s) :
      h.path i l s ∈ Set.Icc (h.path i 0 0 + 3/4*s) (h.path i 0 0 + 5/4*s) := by
    have hv : h.labels.loc l i < (x.b l).m := h.record.rows.valid hl (hb.trans_le (Nat.zero_le _)) hp'
    let j : Fin (x.b l).m := ⟨_,hv⟩
    have ha := (h.labels.aligned hl (hb.trans_le (Nat.zero_le _)) hp').1
    have hm : family ((x.b l).f j) = 2 := ((h.record.rows.names l hl j).1.symm.trans ha.symm).trans hf
    have hv' : x.G.velocity l (h.labels.loc l i) ∈ Set.Icc (3/4:ℝ) (5/4) := by
      have aux (G : FrontHistory) (k i : ℕ) (hi : i < (G.b k).m) :
          G.velocity k i = (G.b k).s ⟨i,hi⟩ := by simp [FrontHistory.velocity,hi]
      exact Set.mem_of_eq_of_mem (aux x.G l _ hv) (((h.rows l hl).legal j).2.2.1.2.2.1 hm)
    have he : h.path i l s = h.path i l (x.t l) + (s-x.t l)*x.G.velocity l (h.labels.loc l i) :=
      x.G.position_eq _ _ _ _
    constructor
    · linarith only [hs.1,he,mul_le_mul_of_nonneg_left hv'.1 (sub_nonneg.mpr hu)]
    · linarith only [hs.2,he,mul_le_mul_of_nonneg_left hv'.2 (sub_nonneg.mpr hu)]
  induction k generalizing t with
  | zero =>
    apply fly 0 hk hp _ t ht
    simp [h.start]
  | succ k ih =>
    apply fly (k+1) hk hp _ t ht
    have hp' := hp.trans_le (h.labels.decreasing i (Nat.le_succ k))
    have hl := Nat.le_of_succ_le hk
    have hv : h.labels.loc k i < (x.b k).m := h.record.rows.valid hl (hb.trans_le (Nat.zero_le _)) hp'
    have ht' := ih hl hp' (h.rows k hl).time
    have hb' : h.labels.birth i ≤ k := by rw [hb]; omega
    have hf' := (h.labels.moves k hk _ (h.labels.retained hk hb' hp)).1
    have he : h.labels.loc (k+1) i = (x.s k).shift (h.labels.loc k i) := by
      simp only [Transfers.loc,site,ite_eq_left hb']; rfl
    have eq : h.path i (k+1) (x.t (k+1)) = h.path i k (x.t (k+1)) := by
      unfold path
      rw [he]
      exact (h.record.rows.matchPos k hk ⟨_,hv⟩ hf').trans (by simp [FrontHistory.position,G,hv])
    rw [eq]
    exact ht'

theorem meet_at (k : ℕ) (hk : k < x.n) (i j : h.book.Key)
    (hi : 0 < h.labels.drop k i) (hj : 0 < h.labels.drop k j) :
    h.path i k (x.t (k+1)) = h.path j k (x.t (k+1)) := by
  obtain ⟨e⟩ := h.edges k hk
  have hl : (x.s k).k = e.l.val := congrArg Splice.k e.splice_eq
  have hr : (x.s k).k+1 = e.r.val := by rw [hl,← e.hit.1]
  have eq (u : h.book.Key) (hu : 0 < h.labels.drop k u) :
      h.path u k (x.t (k+1)) = slabPos (x.b k) (x.t (k+1)) e.r := by
    unfold path
    rcases (h.paid hk u hu).2.2 with he|he
    · rw [he,hl,← e.hit.2.1]
      simp [FrontHistory.position,G]
    rw [he,hr]
    simp [FrontHistory.position,G]
  exact (eq i hi).trans (eq j hj).symm

theorem separate {n : ℕ} (hn : n ≤ x.n) (ht : x.t n ≤ 2)
    (i j : h.book.Key) (bi : h.labels.birth i = 0) (bj : h.labels.birth j = 0)
    (fi : h.labels.kind i = 2) (fj : h.labels.kind j = 2)
    (gap : h.path j 0 0 + 1 < h.path i 0 0)
    (k : ℕ) (hk : k < n) (hi : 0 < h.labels.drop k i) : h.labels.drop k j = 0 := by
  by_contra he
  have hj := lt_of_le_of_ne (h.labels.drop_nn k j) (Ne.symm he)
  have hl := hk.trans_le hn
  have htime := (h.rows k hl.le).time
  have ha := (h.cone i bi fi k hl.le (h.paid hl i hi).2.1 htime).1
  have hb := (h.cone j bj fj k hl.le (h.paid hl j hj).2.1 htime).2
  have hc : x.t (k+1) ≤ x.t n := h.order (by show k+1 ≤ x.n+1; omega)
    (by show n ≤ x.n+1; omega) hk
  linarith only [ha,hb,hc,ht,gap,h.meet_at k hl i j hi hj]


theorem train_survival (sel : h.Selected m) (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    {n : ℕ} (hn : n ≤ x.n) (ht : x.t n ≤ 2)
    (P R : h.book.Key → Prop) [DecidablePred P] [DecidablePred R]
    (hp : ∀ i, P i → h.labels.birth i = 0 ∧ h.labels.dir i = -1)
    (hr : ∀ i, R i → h.labels.birth i = 0 ∧ h.labels.kind i = 2)
    (gap : ∀ i, P i → ∀ j, R j → h.path j 0 0 + 1 < h.path i 0 0) :
    (∑ i with P i, (h.labels.amount i - h.labels.weight i n)) ≤
    16*C*StartRow12.acoustic (x.b 0)*mass (x.b 0) +
    ∑ i with h.labels.dir i = 1 ∧ ¬R i, h.labels.amount i := by
  apply h.survive sel hc hs P R (fun i hi => (hp i hi).2) n hn
  intro k hk i hi hu j hj
  have hf : h.labels.kind i = 2 := by
    by_contra he
    have hz := (hp i hi).2
    norm_num [Transfers.dir,he] at hz
  exact h.separate hn ht i j (hp i hi).1 (hr j hj).1 hf (hr j hj).2 (gap i hi j hj) k hk hu

end Glass.Walk12.Chain.Base


