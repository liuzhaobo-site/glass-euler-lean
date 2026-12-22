import Thin12
import Pay12
import Rule12

namespace Glass.New12.Births
open Initial12 Interaction12 Refine12 Evolution12
variable {G : FrontHistory} {γ δ X ε C : ℝ} {K : Set Point} {B m : ℕ}
  {z : Births G.N B} {u : Routing G.N}

structure ResultAt (G : FrontHistory) (z : Births G.N B) (u : Routing G.N)
    (m : ℕ) (γ δ ε C : ℝ) (K : Set Point) (k : ℕ) where
  l : Fin (G.b k).m
  r : Fin (G.b k).m
  hit : Incident (G.b k) (G.t (k+1)) l r
  ok : RowOK γ δ K (G.b k)
  simple : Bool
  flag : simple = true ↔ m ≤ orderAt (G := G) z u k
  e : Refined γ δ ε C K simple hit ok
  shape : u.s k = splice hit ok e.U.F
  rate : ∀ j < (G.b k).m, u.keep k j = e.parts.rate j
  bill : ∀ j, z.fund (k+1) j = e.parts.born j
  labels : ∀ j : Fin (splice hit ok e.U.F).w, u.fam (k+1) (l.val+j.val) = family (e.d.localFront j)
  smallL : C*size ((G.b k).f l) < 1
  smallR : C*size ((G.b k).f r) < 1/2

namespace ResultAt
variable {k : ℕ} (e : ResultAt G z u m γ δ ε C K k)

theorem find {j : ℕ} (hp : 0 < z.fund (k+1) j) :
    ∃ i : Fin (splice e.hit e.ok e.e.U.F).w, e.l.val + i.val = j ∧ 0 < e.e.T.fresh i := by
  rw [e.bill,Replace.Portions.born] at hp
  split at hp
  next h => exact ⟨⟨j-(splice e.hit e.ok e.e.U.F).k,by omega⟩,Nat.add_sub_of_le h.1,hp⟩
  next => exact (lt_irrefl _ hp).elim

theorem kept {i : Fin (splice e.hit e.ok e.e.U.F).w} (ha : e.e.T.HasInput i) :
    Kept G u k (e.l.val+i.val) := by
  have hl : e.l.val = (splice e.hit e.ok e.e.U.F).k := rfl
  have hr : e.r.val = (splice e.hit e.ok e.e.U.F).k+1 := e.hit.1
  rcases ha with ⟨h,hj⟩|⟨h,hj⟩
  · refine ⟨e.l.val,e.l.isLt,?_,?_⟩
    · rw [e.rate _ e.l.isLt,Replace.Portions.rate,ite_eq_left hl]
      exact h
    · change i.val = (splice e.hit e.ok e.e.U.F).left at hj
      rw [e.shape,hl,hj]
      simp [Splice.shift]
  · refine ⟨e.r.val,e.r.isLt,?_,?_⟩
    · rw [e.rate _ e.r.isLt,Replace.Portions.rate,hr,ite_eq_right (Nat.succ_ne_self _),ite_eq_left rfl]
      exact h
    · change i.val = (splice e.hit e.ok e.e.U.F).right at hj
      rw [e.shape,hr,hl,hj]
      simp [Splice.shift]

include e in
theorem classify (hd : 0 < δ) {j : ℕ} (hp : 0 < z.fund (k+1) j) :
    (((u.s k).a = 3 ∨ (u.s k).b = 3) → Kept G u k j) ∧
    ((u.s k).a ≠ 3 → (u.s k).b ≠ 3 →
      (u.fam (k+1) j = 3 ↔ m ≤ orderAt (G := G) z u k)) := by
  obtain ⟨i,hi,hf⟩ := e.find hp
  have hmesh : 0 < e.e.c.mesh := (by positivity : 0 < δ/4).trans_le e.e.c.bounds.1
  have H := e.e.T.modes hmesh e.smallL e.smallR i hf
  rw [← hi,e.labels,e.e.steps,e.shape]
  refine ⟨fun hx => e.kept (H.1 hx),?_⟩
  intro ha hb
  have hv := H.2 ha hb
  rw [← e.flag]
  exact ⟨fun he => Bool.eq_true_of_not_eq_false (fun hh => hv.1 hh he),hv.2⟩

end ResultAt

theorem dispatch (h : Record (G := G) z u γ δ X K) (hd : 0 < δ)
    (init : ∀ j, 0 < z.fund 0 j → u.fam 0 j ≠ 3)
    (step : ∀ k < G.N, Nonempty (ResultAt G z u m γ δ ε C K k)) :
    Policy G z u m := by
  apply Mode.policy h
  apply Cases.mode h
  refine ⟨init,?_,?_⟩
  · intro k hk ha hb j hp
    obtain ⟨e⟩ := step k hk
    exact (e.classify hd hp).2 ha hb
  · intro k hk hi j hp
    obtain ⟨e⟩ := step k hk
    exact (e.classify hd hp).1 hi

end Glass.New12.Births

namespace Glass.New12.Replace.Portions
open Finset
variable {b : SlabData} {t : ℝ} {s : Splice} {d : Replace b t s} (p : Portions d)
theorem total_born :
    (∑ j ∈ Ico s.k (s.k+s.w), p.born j) = ∑ q, p.fresh q := by
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,← Fin.sum_univ_eq_sum_range (fun k => p.born (s.k+k))]
  apply sum_congr rfl
  intro q _
  simp [born,q.isLt]

theorem bill_le (D : Finset ℕ) (hn : ∀ i, 0 ≤ p.fresh i) :
    (∑ j ∈ D, p.born j) ≤ ∑ q, p.fresh q := by
  rw [← p.total_born]
  let E := Ico s.k (s.k+s.w)
  have eq : (∑ j ∈ D ∩ E, p.born j) = ∑ j ∈ D, p.born j := by
    apply sum_subset inter_subset_left
    intro i hi he
    have h : ¬(s.k ≤ i ∧ i < s.k+s.w) := fun h => he (mem_inter.mpr ⟨hi,mem_Ico.mpr h⟩)
    rw [born,dite_eq_right h]
  rw [← eq]
  apply sum_le_sum_of_subset_of_nonneg inter_subset_right
  intro j _ _
  unfold born
  split
  · apply hn
  · exact le_rfl
end Glass.New12.Replace.Portions

namespace Glass.New12.Births
open Initial12 Interaction12 Refine12 Evolution12 Finset
variable {G : FrontHistory} {γ δ X ε C : ℝ} {K : Set Point} {B m k : ℕ}
  {z : Births G.N B} {u : Routing G.N}

theorem ResultAt.bill_le (e : ResultAt G z u m γ δ ε C K k) (D : Finset ℕ) :
    (∑ j ∈ D, z.fund (k+1) j) ≤
      C * atSite (G.b k) (u.s k).k * atSite (G.b k) ((u.s k).k+1) := by
  simp_rw [e.bill]
  have hl : (u.s k).k = e.l.val := by rw [e.shape]; rfl
  have hr : (u.s k).k+1 = e.r.val := by rw [hl]; exact e.hit.1.symm
  rw [hr,hl]
  simpa [atSite] using (e.e.parts.bill_le D e.e.T.nonneg).trans
    (e.e.payment.1.trans e.e.payment.2)
end Glass.New12.Births

