import Next.ReadPairs
import Paper.Sections.RateMeasure
import Paper.Sections.ColumnMeasure

/-! §7.3. Joint measurability of the two signed coefficients in each row
for fixed routing data. Real division is measurable even at zero, so the
determinant bound used to verify (7.6) is not needed here. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
local instance readPairsMatrixSpace : MeasurableSpace GasMatrix := borel GasMatrix
local instance readPairsMatrixBorel : BorelSpace GasMatrix := ⟨rfl⟩

theorem rowChoice_measurable {X : Type*} [MeasurableSpace X]
    (D : ℝ) {L O I S T : X → GasMatrix}
    (hl : Measurable L) (ho : Measurable O) (hi : Measurable I)
    (hs : Measurable S) (ht : Measurable T) :
    Measurable (fun x => rowChoice D (L x) (O x) (I x) (S x) (T x)) := by
  have hr : Measurable (fun x => rowColumn D (L x) (O x) (I x)) :=
    (hl.add ((measurable_const (a := 1+D)).smul ho)).sub ((measurable_const (a := D)).smul hi)
  have ha : Measurable (fun M : GasMatrix => M 0 1) :=
    (show Continuous (fun M : GasMatrix => M 0 1) from continuous_id.matrix_elem 0 1).measurable
  have hb : Measurable (fun M : GasMatrix => M 2 2) :=
    (show Continuous (fun M : GasMatrix => M 2 2) from continuous_id.matrix_elem 2 2).measurable
  have hd := ((ha.comp hr).mul (hb.comp hs)).sub ((ha.comp hs).mul (hb.comp hr))
  have hf := ((hb.comp hs).mul (ha.comp ht)).sub ((ha.comp hs).mul (hb.comp ht))
  have hy := ((ha.comp hr).mul (hb.comp ht)).sub ((hb.comp hr).mul (ha.comp ht))
  exact (hf.div hd).prodMk (hy.div hd)

namespace LeafTable
variable {γ H : ℝ} {H₀ : ℝ → ℝ} {N n : ℕ}

theorem readPairs_measurable (hg : 1 < γ) (hc : IsCutProfile H₀)
    {F : FieldRun H N n} (ho : F.Observables γ) (σ : Order H N n)
    (j : LaunchBatch H N) (y : LaunchWeights N (TrialLabels H N n)) (d : Fin (10*N)) :
    (∀ l i, Measurable (fun z : ℝ × ℝ => (readPairs γ H₀ F z.1 z.2 σ j y d).ad l i)) ∧
    (∀ l r, Measurable (fun z : ℝ × ℝ => (readPairs γ H₀ F z.1 z.2 σ j y d).ak l r)) ∧
    (∀ r i, Measurable (fun z : ℝ × ℝ => (readPairs γ H₀ F z.1 z.2 σ j y d).kd r i)) := by
  let P := routedBook σ j y d CellPairs.zero
  let M := meshColumns γ F H₀ (principalSet H N n)
  have hm (i) : Measurable (fun z : ℝ × ℝ => M z.1 i) :=
    (ho.meshColumns_measurable hg hc (principalSet H N n) i).comp measurable_fst
  have hout : Measurable (fun z : ℝ × ℝ => sumColumn (M z.1) P.send) :=
    Finset.measurable_fun_sum _ fun i _ => (measurable_const (a := P.send i)).smul (hm i)
  refine ⟨?_,?_,?_⟩
  · intro l i
    exact rowChoice_measurable (P.D l i) (hm (la l)) hout (hm (ld i)) (hm (lk P.dest))
      (ho.runMixB_measurable (la l) (ld i))
  · intro l r
    have ht := ho.runMixB_measurable (la l) (lk r)
    have hu := ho.cellCorrection_measurable hg hc r l
    have hclip := (clipBall_continuous (E := GasMatrix)).measurable.comp
      ((ht.norm.div (measurable_const (a := (2:ℝ)))).prodMk hu)
    exact rowChoice_measurable 0 (hm (la l)) hout hout (hm (lk r)) (ht.sub hclip)
  · intro r i
    exact rowChoice_measurable 0 (hm (la (P.payer r))) (hm (ld i)) (hm (ld i))
      (hm (lk r)) (ho.runMixB_measurable (lk r) (ld i))

end LeafTable
end Glass
