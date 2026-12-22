import Paper.Sections.BookRealize
import Paper.Sections.SolvedLoss
import Paper.Sections.SystemControl

/-! Realizing the geometry test on a reconstructed slice. Launch weights
only use ordinary d columns even when the input set also contains principal
waves. The first coordinate of a column identifies its family. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {γ h₀ δ h V : ℝ} {Z : ℝ → GasMatrix} {M : Labels ι κ ν → GasMatrix}
    {P : CrossingBook ι κ ν}

def OrdinaryD (γ : ℝ) (Z : ℝ → GasMatrix) (D : GasMatrix) : Prop :=
  ∃ φ : ℝ → ℝ, Integrable φ ∧ (∀ x, 0 ≤ φ x) ∧ (∫ x, φ x) = 1 ∧
    D = ordinaryColumn Z φ (gasGenerator γ (-1) 0 (-1))

theorem OrdinaryD.column {D : GasMatrix} (ho : OrdinaryD γ Z D) (V : ℝ) :
    MassColumn γ V Z (-1) 0 (-1) 0 0 D := by
  obtain ⟨φ,hi,hn,hu,rfl⟩ := ho
  exact MassColumn.simple _ _ _ φ (Or.inl ⟨rfl,rfl,rfl⟩) hi hn hu

namespace CrossingBook

/-- Restrict the average to the positive support. No shape is required
for a principal d wave outside this support. -/
theorem send_mass_column (hw : FullSplit P.w)
    (ho : ∀ i, 0 < P.w i → OrdinaryD γ Z (M (ld i))) (V : ℝ) :
    MassColumn γ V Z (-1) 0 (-1) 0 0 (sumColumn M P.send) := by
  let J := {i : κ // 0 < P.w i}
  let e : J → κ := Subtype.val
  have hz : ∀ i ∉ Set.range e, P.w i = 0 := by
    intro i hi
    exact le_antisymm (le_of_not_gt fun h => hi ⟨⟨i,h⟩,rfl⟩) (hw.1 i)
  have hφ : ∀ j : J, OrdinaryD γ Z (M (ld (e j))) := fun j => ho _ j.property
  unfold OrdinaryD at hφ
  choose φ hi hn hu he using hφ
  have hw' : (∑ j : J, P.w (e j)) = 1 :=
    (Fintype.sum_of_injective e Subtype.val_injective _ P.w hz (fun _ => rfl)).trans hw.2
  have heq : (∑ j : J, P.w (e j) • ordinaryColumn Z (φ j) (gasGenerator γ (-1) 0 (-1))) =
      ∑ i, P.w i • M (ld i) := by
    apply Fintype.sum_of_injective e Subtype.val_injective
    · intro i hi
      rw [hz i hi,zero_smul]
    · intro j
      rw [he j]
  rw [send,send_column,← heq]
  exact MassColumn.avg _ φ (fun j => hw.1 (e j)) hw' hi hn hu

/-- The indexed hypotheses are the integrated mass derivatives from (7.4).
At a positive launch weight the ordinary column itself supplies the input
column, so no second column hypothesis is needed there. -/
structure Columns (P : CrossingBook ι κ ν) (γ V : ℝ) (Z : ℝ → GasMatrix)
    (M : Labels ι κ ν → GasMatrix) : Prop where
  weight : FullSplit P.w
  flag : ∀ l i, P.D l i = 0 ∨ P.D l i = 1
  left : ∀ l, ∃ m : ℝ, MassColumn γ V Z 1 0 (-1) 0 (4*shockCoeff γ*m^2) (M (la l))
  ordinary : ∀ i, 0 < P.w i → OrdinaryD γ Z (M (ld i))
  other : ∀ i, P.w i = 0 → ∃ n : ℝ,
    MassColumn γ V Z (-1) 0 (-1) (-deriv (jump γ) n) (-deriv (jump γ) n) (M (ld i))
  stationary : ∀ r, MassColumn γ V Z 0 (-1) 0 (-1) (-1) (M (lk r))

omit [Fintype ν] in
/-- Construction from the spatial integrals in (7.4). The d slot is
either an ordinary integral or a principal integral with zero launch
weight. Zero weight alone does not make an input principal. -/
theorem Columns.of_integrals [DecidableEq ι] [DecidableEq κ] (hg : 1 < γ)
    (hw : FullSplit P.w) (hf : ∀ l i, P.D l i = 0 ∨ P.D l i = 1)
    (p : ι → ι → ℝ) (a : ι → ℝ) (d : κ → ℝ) (φ : Labels ι κ ν → ℝ → ℝ)
    (hp : ∀ l j, p l j ∈ Icc (0:ℝ) 1)
    (ha : ∀ l, 0 ≤ a l) (hta : ∑ l, a l ≤ 2*V)
    (hd : ∀ i, 0 ≤ d i) (htd : ∑ i, d i ≤ 2*V)
    (hi : ∀ n, Integrable (φ n)) (hn : ∀ n x, 0 ≤ φ n x) (hu : ∀ n, (∫ x, φ n x) = 1)
    (hl : ∀ l, M (la l) = principalColumn γ (-1) Z p a (φ ∘ la) l)
    (him : ∀ i, M (ld i) = ordinaryColumn Z (φ (ld i)) (gasGenerator γ (-1) 0 (-1)) ∨
      (P.w i = 0 ∧ M (ld i) = principalColumn γ 1 Z
        (fun i j => if i = j then 1 else 0) d (φ ∘ ld) i))
    (hk : ∀ r, M (lk r) = ordinaryColumn Z (φ (lk r)) (gasGenerator γ 0 (-1) 0)) :
    P.Columns γ V Z M := by
  have hsimple (i : κ)
      (he : M (ld i) = ordinaryColumn Z (φ (ld i)) (gasGenerator γ (-1) 0 (-1))) :
      OrdinaryD γ Z (M (ld i)) := ⟨φ (ld i),hi _,hn _,hu _,he⟩
  refine ⟨hw,hf,?_,?_,?_,?_⟩
  · intro l
    rw [hl]
    exact ⟨∑ j, a j,MassColumn.a p a (φ ∘ la) l hp ha hta
      (fun j => hi (la j)) (fun j => hn (la j)) (fun j => hu (la j))⟩
  · intro i hpos
    exact hsimple i ((him i).resolve_right fun he => hpos.ne' he.1)
  · intro i _
    rcases him i with he|⟨_,he⟩
    · exact ⟨0,((hsimple i he).column V).zero_jump hg⟩
    rw [he]
    exact ⟨d i,MassColumn.d d (φ ∘ ld) i hd htd
      (fun j => hi (ld j)) (fun j => hn (ld j)) (fun j => hu (ld j))⟩
  · intro r
    rw [hk]
    exact MassColumn.simple _ _ _ _ (Or.inr ⟨rfl,rfl,rfl⟩) (hi (lk r)) (hn _) (hu _)

omit [Fintype ι] [Fintype ν] in
theorem Columns.input (hc : P.Columns γ V Z M) (hg : 1 < γ) (i : κ) :
    ∃ n : ℝ, MassColumn γ V Z (-1) 0 (-1)
      (-deriv (jump γ) n) (-deriv (jump γ) n) (M (ld i)) := by
  rcases (hc.weight.1 i).eq_or_lt with he|hi
  · exact hc.other i he.symm
  exact ⟨0,((hc.ordinary i hi).column V).zero_jump hg⟩

theorem Columns.out (hc : P.Columns γ V Z M) :
    MassColumn γ V Z (-1) 0 (-1) 0 0 (sumColumn M P.send) :=
  send_mass_column hc.weight hc.ordinary V

theorem Columns.out_entropy (hc : P.Columns γ V Z M) (hz : ColumnControl γ V h₀ Z) :
    sumColumn M P.send 2 2 = 0 :=
  le_antisymm (hz hc.out).2.2.1.2 (hz hc.out).2.2.1.1

variable {q v Rv : Labels ι κ ν → ℝ} {R : Labels ι κ ν → GasMatrix}
    {U : ι → ν → GasMatrix} {Tad : ι → κ → GasMatrix}
    {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    {adOn : ι → κ → Prop} {akOn : ι → ν → Prop} {kdOn : ν → κ → Prop}

theorem Columns.ad_columns (hc : P.Columns γ V Z M) (hg : 1 < γ)
    (G : P.Geometry γ h₀ δ h V Z q Rv R M)
    (E : P.Equations γ h q v R M U Tad Tak Tkd adOn akOn kdOn) (l : ι) (i : κ) :
    AdColumns h₀ (M (la l)) (sumColumn M P.send) (M (ld i)) (M (lk P.dest)) (Tad l i) := by
  obtain ⟨a,hl⟩ := hc.left l
  obtain ⟨n,hi⟩ := hc.input hg i
  by_cases hon : adOn l i
  · rw [((E.ad l i).1 hon).2.1]
    exact AdColumns.of_fields hg G.control hl hc.out hi (hc.stationary P.dest)
      h q v (G.a l).2 (G.d i).2
  · rw [((E.ad l i).2 hon).2.2]
    exact ⟨rfl,γ,V,a,n,Z,hg,G.control,hl,hc.out,hi,hc.stationary P.dest⟩

theorem Columns.yad_nonneg {B : ℝ} (hc : P.Columns γ V Z M) (hg : 1 < γ) (hh : 0 < h₀)
    (G : P.Geometry γ h₀ δ h V Z q Rv R M)
    (E : P.Equations γ h q v R M U Tad Tak Tkd adOn akOn kdOn)
    (hr : P.Rules h₀ B (q ∘ la) (q ∘ ld) (q ∘ lk) M Tad Tak Tkd)
    (l : ι) (i : κ) : 0 ≤ P.yad l i := by
  rcases hr.ad l i with ⟨_,hy,_⟩|⟨_,ha,hs,he⟩
  · exact hy.ge
  have hf := (hs.coefficients he hh ha (G.density _) (G.density _) (Or.inl rfl)).1
  exact (hc.ad_columns hg G E l i).gain he (hc.flag l i) (by simpa only [one_mul] using hf)

end CrossingBook

/-- Recover each field parameter from the label alternatives. No
assumption on its numerical size beyond the trial mass bound is used. -/
private theorem label_parameter {F : GasMatrix}
    (hg : 1 < γ) (hv : 0 ≤ V) (hs : 2*V ≤ δ)
    (hf : F = gasGenerator γ 0 (-1) 0 ∨
      ∃ ε : ℝ, (ε = -1 ∨ ε = 1) ∧ ∃ m ∈ Icc (0:ℝ) (2*V), F = shockField γ ε m) :
    ∃ x : ℝ, |x| ≤ δ ∧
      (columnQ γ F = 1 → F = shockField γ (-1) x) ∧
      (columnQ γ F = -1 → F = shockField γ 1 x) ∧
      (columnQ γ F = 0 → F = gasGenerator γ 0 (-1) 0) := by
  have hk : columnQ γ (gasGenerator γ 0 (-1) 0) = 0 := columnQ_eq hg rfl
  have hd (ε m : ℝ) : columnQ γ (shockField γ ε m) = -ε := columnQ_eq hg rfl
  rcases hf with rfl | ⟨ε,he,m,hm,rfl⟩
  · refine ⟨0,by rw [abs_zero]; linarith,?_⟩
    norm_num [hk]
  · refine ⟨m, by rw [abs_of_nonneg hm.1]; exact hm.2.trans hs,?_⟩
    rcases he with rfl|rfl <;> norm_num [hd]

/-- A trial with the columns of the corresponding families satisfies the
geometry test at every spatial point. The parameter choice is shared by
the whole time slice. The smallness threshold is independent of the
number of labels, the allocation point and the stationary coefficient. -/
theorem book_geometry {H : ℝ} {p : State} (hg : 1 < γ) (hp : p 1 = 0) (hH : 0 ≤ H)
    (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ V ∈ Icc (0:ℝ) d,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {U : Path} {A : ℝ → GasMatrix} {q : ℝ → Labels ι κ ν → ℝ → ℝ}
      {c : ℝ → Labels ι κ ν → ℝ} {R : ℝ → Labels ι κ ν → GasMatrix} {J : ℝ},
    TrialSystem γ H V J p U A q c R →
    ∀ t ∈ Icc 0 H, ∃ Rv : Labels ι κ ν → ℝ,
    ∀ (P : CrossingBook ι κ ν) (M : Labels ι κ ν → GasMatrix),
      P.Columns γ V (fun y => stateMatrix γ (U t y)) M →
      (∀ n, columnQ γ (R t n) = columnQ γ (M n)) →
      ∀ x, P.Geometry γ (stateMatrix γ p 0 0) δ (stateMatrix γ (U t x) 0 0) V
        (fun y => stateMatrix γ (U t y)) (fun n => q t n x) Rv (R t) M := by
  obtain ⟨s,hs,control⟩ := system_control hg hp hH
  refine ⟨min s (δ/2),lt_min hs (by positivity),?_⟩
  intro V hV ι κ ν _ _ _ U A q c R J sys t ht
  obtain ⟨hv,hsmall⟩ := le_min_iff.mp hV.2
  obtain ⟨hz,hscale⟩ := control V ⟨hV.1,hv⟩ sys t ht
  have hparam := fun n => label_parameter hg hV.1 (show 2*V ≤ δ by linarith only [hsmall])
    ((sys.label t ht n).imp_left And.left)
  choose Rv hb ha hd hk using hparam
  refine ⟨Rv,?_⟩
  intro P M hc he x
  refine ⟨hc.weight,hc.flag,hscale x,fun n => (sys.density t ht n).2.1 x,?_,?_,?_,
    hz,?_,⟨0,0,hc.out⟩,?_,hc.stationary⟩
  · intro l
    obtain ⟨_,hl⟩ := hc.left l
    exact ⟨hb _,ha _ ((he _).trans (hz hl).2.1)⟩
  · intro i
    obtain ⟨_,hi⟩ := hc.input hg i
    exact ⟨hb _,hd _ ((he _).trans (hz hi).2.1)⟩
  · exact fun r => hk _ ((he _).trans (hz (hc.stationary r)).2.1)
  · intro l
    obtain ⟨_,hl⟩ := hc.left l
    exact ⟨_,_,hl⟩
  · intro i
    obtain ⟨_,hi⟩ := hc.input hg i
    exact ⟨_,_,hi⟩

end Glass
