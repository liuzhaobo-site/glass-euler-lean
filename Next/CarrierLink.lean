import Next.LinkGraph
import Next.MeetingBudget

namespace Glass.EntropyRows

variable {α : Type} {N : ℕ} {L R : ℕ → Finset α}

theorem edge_ext {P : EntropyRows} {i j : P.Edge}
    (ht : i.1.val = j.1.val) (hx : i.2.val = j.2.val) : i = j := by
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  change i.val = j.val at ht
  obtain rfl := Fin.ext ht
  exact congrArg (Sigma.mk i) (Fin.ext hx)

def Carries (P : EntropyRows) (H : MeetingOrder α N L R)
    (E : Bool → P.Edge → Finset α) : Prop :=
  P.N ≤ N+1 ∧
  (∀ d i, ∀ a ∈ E d i, H.born a ≤ i.1.val ∧ i.1.val < H.died a ∧
    H.pos i.1.val a = i.2.val ∧ H.family a = (if d then 2 else 0)) ∧
  (∀ d i, ∀ a ∈ E d i, H.born a ≠ i.1.val →
    ∃ j : P.Edge, j.1.val+1 = i.1.val ∧ P.endX j = P.startX i ∧ a ∈ E d j)

theorem carrier_link {P : EntropyRows} {H : MeetingOrder α N L R}
    {E : Bool → P.Edge → Finset α} (h : P.Carries H E) :
    ∃ next : P.Edge → Option P.Edge, P.Linked next ∧
      ∀ d i, ∀ a ∈ E d i, H.born a ≠ i.1.val → ∃ j, next j = some i ∧ a ∈ E d j := by
  classical
  let rel := fun j i : P.Edge => j.1.val+1 = i.1.val ∧ P.endX j = P.startX i ∧
    ∃ d a, a ∈ E d j ∧ a ∈ E d i
  have unique (j i k : P.Edge) (hi : rel j i) (hk : rel j k) : i = k := by
    obtain ⟨ti,_,d,a,ha,ha'⟩ := hi
    obtain ⟨tk,_,e,b,hb,hb'⟩ := hk
    obtain ⟨ba,_,pa,_⟩ := h.2.1 d j a ha
    obtain ⟨bb,_,pb,_⟩ := h.2.1 e j b hb
    obtain ⟨_,da,qa,_⟩ := h.2.1 d i a ha'
    obtain ⟨_,db,qb,_⟩ := h.2.1 e k b hb'
    have hj : j.1.val < N := by have hh := h.1; have hi := i.1.isLt; omega
    rw [← ti] at da
    have qa' := (congrArg (fun n => H.pos n a) ti).trans qa
    rw [← tk] at db
    have qb' := (congrArg (fun n => H.pos n b) tk).trans qb
    exact edge_ext (ti.symm.trans tk)
      (qa'.symm.trans ((H.noSplit _ hj a b ba bb da db (pa.trans pb.symm)).trans qb'))
  let next := fun j => if hj : ∃ i, rel j i then some hj.choose else none
  refine ⟨next,?_,?_⟩
  · intro i j he
    unfold next at he
    split at he
    · rename_i hj
      rw [← Option.some.inj he]
      exact ⟨Nat.lt_of_succ_le hj.choose_spec.1.le,hj.choose_spec.2.1⟩
    · contradiction
  intro d i a ha hn
  obtain ⟨j,tj,hx,hj⟩ := h.2.2 d i a ha hn
  have hr : rel j i := ⟨tj,hx,d,a,hj,ha⟩
  have he : ∃ k, rel j k := ⟨i,hr⟩
  exact ⟨j, by rw [show next j = some he.choose from dite_eq_left he,unique j _ i he.choose_spec hr],hj⟩

end Glass.EntropyRows
