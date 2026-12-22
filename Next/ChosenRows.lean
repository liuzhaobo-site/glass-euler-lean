import Next.RowChoice
import Next.CellRoute
import Paper.Sections.BookExistence

/-! §7.4. Evaluate all three active rows of (7.6) using their prescribed
columns and loads. The plan determines the designated labels and launch weights.
No old allocation coefficient enters the new coefficients. -/
noncomputable section
open Set
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H : ℝ} {N n : ℕ}

def chosenPairs (P : CrossingBook (Fin (count H N n)) (TrialLabels H N n) (Fin (10*N)))
    (w : ℝ) (q v : FieldLabel H N n → ℝ) (R M : FieldLabel H N n → GasMatrix)
    (U : Fin (count H N n) → Fin (10*N) → GasMatrix) : CellPairs H N n where
  ad := fun l i => rowChoice (P.D l i) (M (la l)) (sumColumn M P.send)
    (M (ld i)) (M (lk P.dest)) (mixB w q v R (la l) (ld i))
  ak := fun l r =>
    let T := mixB w q v R (la l) (lk r)
    let O := sumColumn M P.send
    rowChoice 0 (M (la l)) O O (M (lk r)) (T - clipBall (‖T‖ / 2) (U l r))
  kd := fun r i => rowChoice 0 (M (la (P.payer r))) (M (ld i))
    (M (ld i)) (M (lk r)) (mixB w q v R (lk r) (ld i))

private theorem pair_of_book {h speed D f y : ℝ} {L O I S T target : GasMatrix}
    (hn : NearCrossing h (rowColumn D L O I 0 1) (S 0 1)
      (rowColumn D L O I 2 2) (S 2 2))
    (he : BookEquation True speed D f y L O I S T target) :
    rowChoice D L O I S target = (f,y) :=
  rowChoice_of_eq hn ((he.1 trivial).2.2.trans (he.1 trivial).2.1)

private theorem same_of_pairs {ι κ ν : Type} {P Q F : CrossingBook ι κ ν}
    (hp : P.SamePlan Q) (hp' : P.SamePlan F)
    (had : ∀ l i, (Q.ad l i,Q.yad l i) = (F.ad l i,F.yad l i))
    (hak : ∀ l r, (Q.ak l r,Q.yak l r) = (F.ak l r,F.yak l r))
    (hkd : ∀ r i, (Q.kd r i,Q.ykd r i) = (F.kd r i,F.ykd r i)) :
    Q = F := by
  have hw := hp.1.trans hp'.1.symm
  have hd := hp.2.1.trans hp'.2.1.symm
  have hr := hp.2.2.1.trans hp'.2.2.1.symm
  have hD := hp.2.2.2.trans hp'.2.2.2.symm
  have ha : Q.ad = F.ad := funext fun l => funext fun i => congrArg Prod.fst (had l i)
  have hb : Q.ak = F.ak := funext fun l => funext fun r => congrArg Prod.fst (hak l r)
  have hc : Q.kd = F.kd := funext fun r => funext fun i => congrArg Prod.fst (hkd r i)
  have ya : Q.yad = F.yad := funext fun l => funext fun i => congrArg Prod.snd (had l i)
  have yb : Q.yak = F.yak := funext fun l => funext fun r => congrArg Prod.snd (hak l r)
  have yc : Q.ykd = F.ykd := funext fun r => funext fun i => congrArg Prod.snd (hkd r i)
  cases Q
  cases F
  congr 1

theorem chosenPairs_equations {γ h δ w V : ℝ}
    {P Q : CrossingBook (Fin (count H N n)) (TrialLabels H N n) (Fin (10*N))}
    {Z : ℝ → GasMatrix} {q v Rv : FieldLabel H N n → ℝ}
    {R M : FieldLabel H N n → GasMatrix} {U : Fin (count H N n) → Fin (10*N) → GasMatrix}
    (hh : 0 < h) (he : BookExistence γ h δ)
    (hg : P.Geometry γ h δ w V Z q Rv R M)
    (hu : ∀ l r, U l r = gasGenerator γ 0 (U l r 2 2) (U l r 0 1))
    (vad : ∀ l i, v (la l) - v (ld i) ∈ Icc (1/2:ℝ) 3)
    (vak : ∀ l r, v (la l) - v (lk r) ∈ Icc (1/2:ℝ) 3)
    (vkd : ∀ r i, v (lk r) - v (ld i) ∈ Icc (1/2:ℝ) 3)
    (hp : P.SamePlan Q)
    (had : ∀ l i, (Q.ad l i,Q.yad l i) = (chosenPairs P w q v R M U).ad l i)
    (hak : ∀ l r, (Q.ak l r,Q.yak l r) = (chosenPairs P w q v R M U).ak l r)
    (hkd : ∀ r i, (Q.kd r i,Q.ykd r i) = (chosenPairs P w q v R M U).kd r i) :
    ∃ Tad Tak Tkd, Q.Equations γ w q v R M U Tad Tak Tkd
      (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) := by
  obtain ⟨F,⟨hp',E⟩,_⟩ := he P U (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
    hg hu (fun l i _ => vad l i) (fun l r _ => vak l r) (fun r i _ => vkd r i)
  have hsend : F.send = P.send := by rw [CrossingBook.send,hp'.1]; rfl
  obtain ⟨_,_,ho⟩ := hg.out
  have heq : Q = F := by
    apply same_of_pairs hp hp'
    · intro l i
      obtain ⟨_,_,hl⟩ := hg.left l
      obtain ⟨_,_,hi⟩ := hg.input i
      have ea := E.ad l i
      rw [hp'.2.2.2,hsend,hp'.2.1] at ea
      exact (had l i).trans (pair_of_book
        (ColumnControl.near hg.control hh (hg.flag l i) hl ho hi (hg.stationary P.dest)) ea)
    · intro l r
      obtain ⟨_,_,hl⟩ := hg.left l
      have eb := E.ak l r
      rw [hsend] at eb
      exact (hak l r).trans (pair_of_book
        (ColumnControl.near hg.control hh (Or.inl rfl) hl ho ho (hg.stationary r)) eb)
    · intro r i
      obtain ⟨_,_,hl⟩ := hg.left (P.payer r)
      obtain ⟨_,_,hi⟩ := hg.input i
      have ec := E.kd r i
      rw [hp'.2.2.1] at ec
      exact (hkd r i).trans (pair_of_book
        (ColumnControl.near hg.control hh (Or.inl rfl) hl hi hi (hg.stationary r)) ec)
  rw [heq]
  exact ⟨_,_,_,E⟩

end Glass.LeafTable
