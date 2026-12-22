import Paper.Sections.RowParameters

/-! §7.4. Simultaneous pointwise existence and uniqueness of all rows of
(7.6) for a prescribed launch distribution, destination, payer map and
designation indicators. The activity masks may be empty. -/
noncomputable section
open Set
open scoped Classical Matrix.Norms.Operator
namespace Glass

def maskedTarget (onRow : Prop) (T : GasMatrix) : GasMatrix := if onRow then T else 0

private theorem solve_masked_row {h A B σ q p D : ℝ} {L O I S : GasMatrix}
    (onRow : Prop) (speed : ℝ) (T : GasMatrix) (hv : onRow → speed ∈ Icc (1/2:ℝ) 3)
    (hs : onRow → RowSolved h A B σ q p D L O I S T) :
    ∃ f y : ℝ, BookEquation onRow speed D f y L O I S (maskedTarget onRow T) T ∧
      ∀ F Y : ℝ, BookEquation onRow speed D F Y L O I S (maskedTarget onRow T) T →
        F = f ∧ Y = y := by
  by_cases ho : onRow
  · obtain ⟨f,y,he,hu,_⟩ := hs ho
    have ht : maskedTarget onRow T = T := ite_eq_left ho
    refine ⟨f,y,⟨fun _ => ⟨hv ho,ht,he.trans ht.symm⟩,fun hn => (hn ho).elim⟩,?_⟩
    exact fun F Y H => hu F Y (((H.1 ho).2.2).trans ht)
  · refine ⟨0,0,⟨fun h => (ho h).elim,fun _ => ⟨rfl,rfl,ite_eq_right ho⟩⟩,?_⟩
    exact fun F Y H => ⟨(H.2 ho).1,(H.2 ho).2.1⟩

namespace CrossingBook

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {P Q : CrossingBook ι κ ν} {γ h δ w V : ℝ} {Z : ℝ → GasMatrix}
    {q Rv : Labels ι κ ν → ℝ} {R M : Labels ι κ ν → GasMatrix}

def SamePlan (P Q : CrossingBook ι κ ν) : Prop :=
  Q.w = P.w ∧ Q.dest = P.dest ∧ Q.payer = P.payer ∧ Q.D = P.D

theorem SamePlan.geometry (hp : P.SamePlan Q) (G : P.Geometry γ h δ w V Z q Rv R M) :
    Q.Geometry γ h δ w V Z q Rv R M := by
  obtain ⟨hw,_,_,hd⟩ := hp
  refine ⟨hw.symm ▸ G.weight,?_,G.scale,G.density,G.a,G.d,G.k,G.control,G.left,?_,
    G.input,G.stationary⟩
  · rw [hd]
    exact G.flag
  · rw [send,hw]
    exact G.out

omit [Fintype ι] [Fintype ν] in
theorem SamePlan.columns (hp : P.SamePlan Q) (C : P.Columns γ V Z M) :
    Q.Columns γ V Z M := by
  obtain ⟨hw,_,_,hd⟩ := hp
  refine ⟨hw.symm ▸ C.weight,?_,C.left,?_,?_,C.stationary⟩
  · rw [hd]
    exact C.flag
  · rw [hw]
    exact C.ordinary
  · rw [hw]
    exact C.other

theorem Geometry.mono {s : ℝ} (G : P.Geometry γ h δ w V Z q Rv R M) (hs : δ ≤ s) :
    P.Geometry γ h s w V Z q Rv R M :=
  ⟨G.weight,G.flag,G.scale,G.density,fun l => ⟨(G.a l).1.trans hs,(G.a l).2⟩,
    fun i => ⟨(G.d i).1.trans hs,(G.d i).2⟩,G.k,G.control,G.left,G.out,G.input,G.stationary⟩

end CrossingBook

/-- Only the four planning fields of P are used. The six arrays of
coefficients belong to the uniquely determined Q. The speed separation
is required only on active pairs. -/
def BookExistence (γ h δ : ℝ) : Prop :=
  ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] (P : CrossingBook ι κ ν)
      {w V : ℝ} {Z : ℝ → GasMatrix} {q v Rv : Labels ι κ ν → ℝ}
      {R M : Labels ι κ ν → GasMatrix} (U : ι → ν → GasMatrix)
      (adOn : ι → κ → Prop) (akOn : ι → ν → Prop) (kdOn : ν → κ → Prop),
    P.Geometry γ h δ w V Z q Rv R M →
    (∀ l r, U l r = gasGenerator γ 0 (U l r 2 2) (U l r 0 1)) →
    (∀ l i, adOn l i → v (la l) - v (ld i) ∈ Icc (1/2:ℝ) 3) →
    (∀ l r, akOn l r → v (la l) - v (lk r) ∈ Icc (1/2:ℝ) 3) →
    (∀ r i, kdOn r i → v (lk r) - v (ld i) ∈ Icc (1/2:ℝ) 3) →
    ∃! Q : CrossingBook ι κ ν, P.SamePlan Q ∧ Q.Equations γ w q v R M U
      (fun l i => maskedTarget (adOn l i) (mixB w q v R (la l) (ld i)))
      (fun l r => let T := mixB w q v R (la l) (lk r)
                  maskedTarget (akOn l r) (T - clipBall (‖T‖/2) (U l r)))
      (fun r i => maskedTarget (kdOn r i) (mixB w q v R (lk r) (ld i)))
      adOn akOn kdOn

theorem book_existence {γ h : ℝ} (hg : 1 < γ) (hh : 0 < h) :
    ∃ δ A B : ℝ, 0 < δ ∧ 0 < A ∧ 0 < B ∧
      BookExistence γ h δ ∧ RowParameters γ h δ A B := by
  obtain ⟨s,A,B,hs,hA,hB,params⟩ := row_parameters hg hh
  obtain ⟨d,a,b,hd,_,_,solve⟩ := crossing_rules hg hh
  refine ⟨min s d,A,B,lt_min hs hd,hA,hB,?_,?_⟩
  · intro ι κ ν _ _ _ P w V Z q v Rv R M U adOn akOn kdOn G hu vad vak vkd
    have G' := G.mono (min_le_right s d)
    obtain ⟨_,_,ho⟩ := G'.out
    have hz : |(0 : ℝ)| ≤ d := by simpa using hd.le
    have adRows := fun l i => solve_masked_row (h := h) (A := a) (B := b) (σ := 1)
      (q := q (la l)) (p := q (ld i)) (D := P.D l i) (L := M (la l))
      (O := sumColumn M P.send) (I := M (ld i)) (S := M (lk P.dest))
      (adOn l i) _ (mixB w q v R (la l) (ld i)) (vad l i) (by
        intro hon
        obtain ⟨_,_,hl⟩ := G'.left l
        obtain ⟨_,_,hi⟩ := G'.input i
        exact (solve _ _ _ (G'.a l).1 (G'.d i).1 G'.scale q v R (la l) (ld i)
          (vad l i hon) (G'.density _) (G'.density _) G'.control hl ho hi
          (G'.stationary P.dest)).1 (G'.a l).2 (G'.d i).2 _ (G'.flag l i))
    have akRows := fun l r => solve_masked_row (h := h) (A := a) (B := b) (σ := 1)
      (q := q (la l)) (p := q (lk r)) (D := 0) (L := M (la l))
      (O := sumColumn M P.send) (I := sumColumn M P.send) (S := M (lk r))
      (akOn l r) _ (let T := mixB w q v R (la l) (lk r)
                    T - clipBall (‖T‖/2) (U l r)) (vak l r) (by
        intro hon
        obtain ⟨_,_,hl⟩ := G'.left l
        exact (solve _ _ _ (G'.a l).1 hz G'.scale q v R (la l) (lk r)
          (vak l r hon) (G'.density _) (G'.density _) G'.control hl ho ho
          (G'.stationary r)).2.1 (G'.a l).2 (G'.k r) _ (hu l r))
    have kdRows := fun r i => solve_masked_row (h := h) (A := a) (B := b) (σ := -1)
      (q := q (lk r)) (p := q (ld i)) (D := 0) (L := M (la (P.payer r)))
      (O := M (ld i)) (I := M (ld i)) (S := M (lk r))
      (kdOn r i) _ (mixB w q v R (lk r) (ld i)) (vkd r i) (by
        intro hon
        obtain ⟨_,_,hl⟩ := G'.left (P.payer r)
        obtain ⟨_,_,hi⟩ := G'.input i
        exact (solve _ _ _ hz (G'.d i).1 G'.scale q v R (lk r) (ld i)
          (vkd r i hon) (G'.density _) (G'.density _) G'.control hl hi hi
          (G'.stationary r)).2.2 (G'.k r) (G'.d i).2)
    choose ad yad had using adRows
    choose ak yak hak using akRows
    choose kd ykd hkd using kdRows
    refine ⟨⟨P.w,P.dest,P.payer,P.D,ad,ak,kd,yad,yak,ykd⟩,
      ⟨⟨rfl,rfl,rfl,rfl⟩,hu,fun l i => (had l i).1,fun l r => (hak l r).1,
        fun r i => (hkd r i).1⟩,?_⟩
    rintro Q ⟨⟨hw,hde,hpa,hD⟩,E⟩
    have hsend : Q.send = P.send := by rw [CrossingBook.send,hw]; rfl
    have adEq (l i) : Q.ad l i = ad l i ∧ Q.yad l i = yad l i := by
      apply (had l i).2
      rw [← hD,← hsend,← hde]
      exact E.ad l i
    have akEq (l r) : Q.ak l r = ak l r ∧ Q.yak l r = yak l r := by
      apply (hak l r).2
      rw [← hsend]
      exact E.ak l r
    have kdEq (r i) : Q.kd r i = kd r i ∧ Q.ykd r i = ykd r i := by
      apply (hkd r i).2
      rw [← hpa]
      exact E.kd r i
    have ea : Q.ad = ad := funext fun l => funext fun i => (adEq l i).1
    have eb : Q.ak = ak := funext fun l => funext fun r => (akEq l r).1
    have ec : Q.kd = kd := funext fun r => funext fun i => (kdEq r i).1
    have ya : Q.yad = yad := funext fun l => funext fun i => (adEq l i).2
    have yb : Q.yak = yak := funext fun l => funext fun r => (akEq l r).2
    have yc : Q.ykd = ykd := funext fun r => funext fun i => (kdEq r i).2
    cases Q
    congr 1
  · intro ι κ ν _ _ _ P w V Z q v Rv R M U Tad Tak Tkd adOn akOn kdOn mI md G
    exact params P mI md (G.mono (min_le_left s d))

end Glass
