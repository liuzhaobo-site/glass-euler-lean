import Paper.Sections.CrossingBook
import Paper.Sections.CrossingRules

/-! (7.6) at a fixed allocation point. Each row can be omitted. For a
retained row the target is the actual bracket, with the prescribed
projection in the middle row. All active lower bounds use one constant. -/
noncomputable section
open Set
open scoped Matrix.Norms.Operator
namespace Glass

def BookEquation (active : Prop) (speed D f y : ℝ) (L O I S T target : GasMatrix) : Prop :=
  (active → speed ∈ Icc (1/2:ℝ) 3 ∧ T = target ∧ f • rowColumn D L O I + y • S = T) ∧
  (¬active → f = 0 ∧ y = 0 ∧ T = 0)

theorem BookEquation.solve {active : Prop} {h A B σ q p speed D f y : ℝ}
    {L O I S T target : GasMatrix} (he : BookEquation active speed D f y L O I S T target)
    (ha : 0 < A)
    (hs : speed ∈ Icc (1/2:ℝ) 3 → RowSolved h A B σ q p D L O I S target) :
    SolvedEntry h B σ q p D f y L O I S T ∧ (active → A/(12*h)*(q*p) ≤ σ*f) := by
  by_cases hon : active
  · obtain ⟨hv,rfl,heq⟩ := he.1 hon
    have hr := hs hv
    refine ⟨Or.inr ⟨A,ha,hr,heq⟩,fun _ => ?_⟩
    obtain ⟨F,Y,_,hu,hl,_⟩ := hr
    rw [(hu f y heq).1]
    exact hl
  · exact ⟨Or.inl (he.2 hon),fun h => (hon h).elim⟩

namespace CrossingBook
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] (P : CrossingBook ι κ ν)

/-- Scale, columns and fields at one point. State-dependent field
parameters for different labels need not be equal. -/
structure Geometry (γ h₀ δ h V : ℝ) (Z : ℝ → GasMatrix)
    (q Rv : Labels ι κ ν → ℝ) (R M : Labels ι κ ν → GasMatrix) : Prop where
  weight : FullSplit P.w
  flag : ∀ l i, P.D l i = 0 ∨ P.D l i = 1
  scale : h ∈ Icc (h₀/2) (2*h₀)
  density : ∀ n, 0 ≤ q n
  a : ∀ l, |Rv (la l)| ≤ δ ∧ R (la l) = shockField γ (-1) (Rv (la l))
  d : ∀ i, |Rv (ld i)| ≤ δ ∧ R (ld i) = shockField γ 1 (Rv (ld i))
  k : ∀ r, R (lk r) = gasGenerator γ 0 (-1) 0
  control : ColumnControl γ V h₀ Z
  left : ∀ l, ∃ lo hi, MassColumn γ V Z 1 0 (-1) lo hi (M (la l))
  out : ∃ lo hi, MassColumn γ V Z (-1) 0 (-1) lo hi (sumColumn M P.send)
  input : ∀ i, ∃ lo hi, MassColumn γ V Z (-1) 0 (-1) lo hi (M (ld i))
  stationary : ∀ r, MassColumn γ V Z 0 (-1) 0 (-1) (-1) (M (lk r))

/-- U includes the indicator and the density before projection. -/
structure Equations (γ h : ℝ) (q v : Labels ι κ ν → ℝ) (R M : Labels ι κ ν → GasMatrix)
    (U : ι → ν → GasMatrix) (Tad : ι → κ → GasMatrix) (Tak : ι → ν → GasMatrix)
    (Tkd : ν → κ → GasMatrix) (adOn : ι → κ → Prop) (akOn : ι → ν → Prop)
    (kdOn : ν → κ → Prop) : Prop where
  correction : ∀ l r, U l r = gasGenerator γ 0 (U l r 2 2) (U l r 0 1)
  ad : ∀ l i, BookEquation (adOn l i) (v (la l) - v (ld i)) (P.D l i)
    (P.ad l i) (P.yad l i) (M (la l)) (sumColumn M P.send) (M (ld i)) (M (lk P.dest))
    (Tad l i) (mixB h q v R (la l) (ld i))
  ak : ∀ l r, let T := mixB h q v R (la l) (lk r)
    BookEquation (akOn l r) (v (la l) - v (lk r)) 0 (P.ak l r) (P.yak l r)
      (M (la l)) (sumColumn M P.send) (sumColumn M P.send) (M (lk r))
      (Tak l r) (T - clipBall (‖T‖/2) (U l r))
  kd : ∀ r i, BookEquation (kdOn r i) (v (lk r) - v (ld i)) 0 (P.kd r i) (P.ykd r i)
    (M (la (P.payer r))) (M (ld i)) (M (ld i)) (M (lk r))
    (Tkd r i) (mixB h q v R (lk r) (ld i))

end CrossingBook

theorem book_realize {γ h₀ : ℝ} (hg : 1 < γ) (hh₀ : 0 < h₀) :
    ∃ δ A B : ℝ, 0 < δ ∧ 0 < A ∧ 0 < B ∧
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] (P : CrossingBook ι κ ν)
      {h V : ℝ} {Z : ℝ → GasMatrix} {q v Rv : Labels ι κ ν → ℝ}
      {R M : Labels ι κ ν → GasMatrix} {U : ι → ν → GasMatrix}
      {Tad : ι → κ → GasMatrix} {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
      {adOn : ι → κ → Prop} {akOn : ι → ν → Prop} {kdOn : ν → κ → Prop},
      P.Geometry γ h₀ δ h V Z q Rv R M →
      P.Equations γ h q v R M U Tad Tak Tkd adOn akOn kdOn →
      P.Rules h₀ B (q ∘ la) (q ∘ ld) (q ∘ lk) M Tad Tak Tkd ∧
      (∀ l i, adOn l i → A/(12*h₀)*(q (la l)*q (ld i)) ≤ P.ad l i) ∧
      (∀ l r, akOn l r → A/(12*h₀)*(q (la l)*q (lk r)) ≤ P.ak l r) ∧
      (∀ r i, kdOn r i → A/(12*h₀)*(q (lk r)*q (ld i)) ≤ -P.kd r i) := by
  obtain ⟨δ,A,B,hδ,hA,hB,solve⟩ := crossing_rules hg hh₀
  refine ⟨δ,A,B,hδ,hA,hB,?_⟩
  intro ι κ ν _ _ _ P h V Z q v Rv R M U Tad Tak Tkd adOn akOn kdOn G E
  obtain ⟨_,_,ho⟩ := G.out
  have hz : |(0 : ℝ)| ≤ δ := by simpa using hδ.le
  have ad := fun (l : ι) (i : κ) => (E.ad l i).solve hA (by
    intro hv
    obtain ⟨_,_,hl⟩ := G.left l
    obtain ⟨_,_,hi⟩ := G.input i
    exact (solve _ _ _ (G.a l).1 (G.d i).1 G.scale q v R (la l) (ld i) hv
      (G.density _) (G.density _) G.control hl ho hi (G.stationary P.dest)).1
        (G.a l).2 (G.d i).2 _ (G.flag l i))
  have ak := fun (l : ι) (r : ν) => (E.ak l r).solve hA (by
    intro hv
    obtain ⟨_,_,hl⟩ := G.left l
    exact (solve _ _ _ (G.a l).1 hz G.scale q v R (la l) (lk r) hv
      (G.density _) (G.density _) G.control hl ho ho (G.stationary r)).2.1
        (G.a l).2 (G.k r) _ (E.correction l r))
  have kd := fun (r : ν) (i : κ) => (E.kd r i).solve hA (by
    intro hv
    obtain ⟨_,_,hl⟩ := G.left (P.payer r)
    obtain ⟨_,_,hi⟩ := G.input i
    exact (solve _ _ _ hz (G.d i).1 G.scale q v R (lk r) (ld i) hv
      (G.density _) (G.density _) G.control hl hi hi (G.stationary r)).2.2
        (G.k r) (G.d i).2)
  refine ⟨⟨G.weight,G.flag,fun l i => (ad l i).1,fun l r => (ak l r).1,
    fun r i => (kd r i).1⟩,?_,?_,?_⟩
  · exact fun l i => by simpa only [one_mul] using (ad l i).2
  · exact fun l r => by simpa only [one_mul] using (ak l r).2
  · exact fun r i => by simpa only [neg_one_mul] using (kd r i).2

end Glass
