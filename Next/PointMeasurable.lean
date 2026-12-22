import Next.ReadMeasurable
import Next.RateRegular
import Next.SlicePairs

/-! §§7.3, 8.4. Spatial measurability before constructing an orbit.
The cell and time cutoffs are part of the actual pointwise rate. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
local instance pointRateMeasurableSpace : MeasurableSpace GasMatrix := borel GasMatrix
local instance pointRateBorelSpace : BorelSpace GasMatrix := ⟨rfl⟩

variable {H : ℝ} {N n : ℕ}

set_option maxHeartbeats 500000 in
theorem routed_rate_measurable (σ : Order H N n) (j : LaunchBatch H N)
    (y : LaunchWeights N (TrialLabels H N n)) (d : Fin (10*N))
    {q : ℝ → CellPairs H N n}
    (had : ∀ l i, Measurable (fun z => (q z).ad l i))
    (hak : ∀ l r, Measurable (fun z => (q z).ak l r))
    (hkd : ∀ r i, Measurable (fun z => (q z).kd r i)) (i : FieldLabel H N n) :
    Measurable (fun z => (routedBook σ j y d (q z)).rate i) := by
  have h : MeasurableRows (fun _ z => routedBook σ j y d (q z)) := by
    refine ⟨fun _ => measurable_const,fun _ _ => measurable_const,?_,?_,
      fun l i => (had l i).fst.comp measurable_snd,
      fun l r => (hak l r).fst.comp measurable_snd,
      fun r i => (hkd r i).fst.comp measurable_snd,
      fun l i => (had l i).snd.comp measurable_snd,
      fun l r => (hak l r).snd.comp measurable_snd,
      fun r i => (hkd r i).snd.comp measurable_snd⟩
    · exact fun r => (measurable_const (a := d)) (measurableSet_singleton r)
    · exact fun r l => (measurable_const (a := σ.symm (comp H N n (r,j))))
        (measurableSet_singleton l)
  have hs : Measurable (fun z : ℝ => ((0:ℝ),z)) := measurable_const.prodMk measurable_id
  have he := (h.rate_measurable i).comp hs
  simp only [Function.comp_def] at he
  exact he

set_option maxHeartbeats 700000 in
private theorem selected_rate_measurable (σ : Order H N n) (j : LaunchBatch H N)
    (y : LaunchWeights N (TrialLabels H N n)) (hN : 0 < N) (t : ℝ)
    (q : Fin (10*N) → ℝ → CellPairs H N n)
    (had : ∀ d l i, Measurable (fun z => (q d z).ad l i))
    (hak : ∀ d l r, Measurable (fun z => (q d z).ak l r))
    (hkd : ∀ d r i, Measurable (fun z => (q d z).kd r i)) (i : FieldLabel H N n) :
    Measurable (fun z => (routedBook σ j y (destination hN z)
      (if z ∈ meshCell 0 N (destination hN z).val then
        (if t ∈ Icc 0 H then q (destination hN z) z else CellPairs.zero)
      else CellPairs.zero)).rate i) := by
  let f := fun a : ℝ × Fin (10*N) => (routedBook σ j y a.2
    (if a.1 ∈ meshCell 0 N a.2.val then
      (if t ∈ Icc 0 H then q a.2 a.1 else CellPairs.zero)
    else CellPairs.zero)).rate i
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left
    intro d
    by_cases ht : t ∈ Icc 0 H
    · let g := fun p => (routedBook σ j y d p).rate i
      change Measurable (fun z => g (if z ∈ meshCell 0 N d.val then
        (if t ∈ Icc 0 H then q d z else CellPairs.zero) else CellPairs.zero))
      simp only [ite_eq_left ht,apply_ite g]
      exact Measurable.ite (show MeasurableSet (meshCell 0 N d.val) from measurableSet_Icc)
        (routed_rate_measurable σ j y d (q := q d) (had d) (hak d) (hkd d) i) measurable_const
    simp only [f,ite_eq_right ht,ite_self]
    exact measurable_const
  have hs : Measurable (fun z : ℝ => (z,destination hN z)) :=
    measurable_id.prodMk (destination_measurable hN)
  have he := hf.comp hs
  simp only [Function.comp_def,f] at he
  exact he

theorem actual_rate_measurable (γ : ℝ) (H₀ φ : ℝ → ℝ) (c b : ℝ) (σ : Order H N n)
    (hN : 0 < N) (j : LaunchBatch H N) (P : CutPattern (count H N n)) (p : Branch c b σ)
    (y : LaunchWeights N (TrialLabels H N n)) (t : ℝ) (v : EState H N n)
    (hφ : Continuous φ)
    (hA : Continuous (fun z => stateMatrix γ (sliceProfile γ H₀ φ (meshWidth 0 N)
      (leftStart σ p) (meshCenter N) (principalSet H N n) t v z))) (i : FieldLabel H N n) :
    Measurable (fun z => (actualBook γ H₀ φ c b σ hN j P p y t v z).rate i) := by
  let w := meshWidth 0 N
  let Z := leftStart σ p
  let Y := meshCenter N
  let S := principalSet H N n
  let A := fun z => stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t v z)
  let u := sliceVelocity γ H₀ φ w Z Y S (TrialLabels.table H N n).time (launchTime j) P t v
  let R := sliceField γ H₀ w Z S t v
  let M := sliceColumns γ H₀ φ w Z Y S t v A
  let Q := fun d => routedBook σ j y d CellPairs.zero
  let O := fun d => sumColumn M (Q d).send
  have hq (k : FieldLabel H N n) : Measurable (sliceQ φ w Y v k) := by
    unfold sliceQ leafShape
    exact (continuous_const.mul (continuous_const.mul
      (hφ.comp ((continuous_id.sub continuous_const).div_const _)))).measurable
  have ha : Measurable (fun z => A z 0 0) := (hA.matrix_elem 0 0).measurable
  have hb (l k : FieldLabel H N n) : Measurable (fun z =>
      mixB (A z 0 0) (fun a => sliceQ φ w Y v a z) u R l k) :=
    (((ha.mul (measurable_const (a := u l - u k))).mul (hq l)).mul (hq k)).smul
      (measurable_const (a := gasBracket (R l) (R k)))
  have hu (l r) : Measurable (fun z => slicePayment γ H₀ φ Z P t v A z l r) :=
    ((hq (la l)).smul (measurable_const (a := sliceCut γ H₀ φ w Z Y P t v A l))).indicator
      (show MeasurableSet (meshCell 0 N r.val) from measurableSet_Icc)
  have hm (a) : Measurable (fun _ : ℝ => M a) := measurable_const
  have ho (d) : Measurable (fun _ : ℝ => O d) := measurable_const
  refine selected_rate_measurable σ j y hN t (actualPairs γ H₀ φ c b σ j P p y t v) ?_ ?_ ?_ i
  · intro d l k
    exact rowChoice_measurable ((Q d).D l k) (hm (la l)) (ho d) (hm (ld k)) (hm (lk d))
      (hb (la l) (ld k))
  · intro d l r
    have ht := hb (la l) (lk r)
    have hclip := (clipBall_continuous (E := GasMatrix)).measurable.comp
      ((ht.norm.div (measurable_const (a := (2:ℝ)))).prodMk (hu l r))
    exact rowChoice_measurable 0 (hm (la l)) (ho d) (ho d) (hm (lk r)) (ht.sub hclip)
  · intro d r k
    exact rowChoice_measurable 0 (hm (la ((Q d).payer r))) (hm (ld k)) (hm (ld k))
      (hm (lk r)) (hb (lk r) (ld k))

end Glass.LeafTable
