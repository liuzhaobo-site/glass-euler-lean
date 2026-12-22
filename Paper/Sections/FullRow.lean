import Paper.Sections.CrossingRules
import Paper.Sections.LaunchGrid

/-! Exact distribution of (7.6) into actual labels. A launch candidate
map need not be injective. Contributions reaching the same label add. -/
noncomputable section
open Set
open scoped Matrix.Norms.Operator
namespace Glass

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

def FullSplit (w : ι → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1

omit [DecidableEq ι] in
theorem FullSplit.law {w : ι → ℝ} (hw : FullSplit w) : SplitLaw w := ⟨hw.1,hw.2.le⟩

def atomSplit (l : ι) (i : ι) : ℝ := if l = i then 1 else 0
def sendSplit (e : κ → ι) (w : κ → ℝ) (i : ι) : ℝ := ∑ j, w j * atomSplit (e j) i
def sumColumn (M : ι → GasMatrix) (w : ι → ℝ) := ∑ i, w i • M i

theorem atom_full (l : ι) : FullSplit (atomSplit l) := by
  constructor
  · intro i
    unfold atomSplit
    split <;> simp
  · simp [atomSplit]

theorem send_full (e : κ → ι) {w : κ → ℝ} (hw : FullSplit w) : FullSplit (sendSplit e w) := by
  refine ⟨fun i => Finset.sum_nonneg (fun j _ =>
    mul_nonneg (hw.1 j) ((atom_full _).1 i)),?_⟩
  unfold sendSplit
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,fun l => (atom_full l).2,mul_one]
  exact hw.2

theorem launch_full {H₀ : ℝ → ℝ} {w : ℝ} {P : ℕ}
    (h : IsCutProfile H₀) (hw : 0 < w) (hr : w ≤ launchResolution P)
    (c : ℝ) (Y : Fin P → ℝ) (e : Fin (launchSize w) → ι) :
    FullSplit (sendSplit e (launchWeight H₀ w (launchGrid w c) Y)) := by
  obtain ⟨hm,hn,_⟩ := launchGrid_weights h hw hr c Y
  exact send_full e ⟨fun i => (hn i).1,hm⟩

theorem atom_column (M : ι → GasMatrix) (l : ι) : sumColumn M (atomSplit l) = M l := by
  simp [sumColumn,atomSplit,ite_smul]

theorem send_column (M : ι → GasMatrix) (e : κ → ι) (w : κ → ℝ) :
    sumColumn M (sendSplit e w) = ∑ j, w j • M (e j) := by
  unfold sumColumn sendSplit
  simp_rw [Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.smul_sum]
  exact congrArg (fun z : GasMatrix => w j • z) (atom_column M (e j))

omit [DecidableEq ι] in
theorem alloc_column (M : ι → GasMatrix) (u v b k : ι → ℝ) (D f y : ℝ) :
    sumColumn M (rowAllocation u v b k D f y) =
      f • rowColumn D (sumColumn M u) (sumColumn M v) (sumColumn M b) + y • sumColumn M k := by
  unfold sumColumn rowAllocation rowColumn
  simp only [Finset.smul_sum,smul_add,smul_sub,add_smul,sub_smul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,smul_smul]
  simp only [mul_comm,mul_left_comm]

omit [DecidableEq ι] in
theorem RowSolved.realized {h A B σ q p D : ℝ} {T : GasMatrix}
    (M : ι → GasMatrix) {u v b k : ι → ℝ}
    (hu : FullSplit u) (hv : FullSplit v) (hb : FullSplit b) (hk : FullSplit k)
    (he : RowSolved h A B σ q p D (sumColumn M u) (sumColumn M v)
      (sumColumn M b) (sumColumn M k) T) :
    ∃ f y : ℝ, ∃ F : ι → ℝ, F = rowAllocation u v b k D f y ∧
      sumColumn M F = T ∧ AllocatedPair h B q p F ∧
      (∑ i, F i) = 2*f+y ∧ A/(12*h)*(q*p) ≤ σ*f ∧ σ*f ≤ 2*B/h*(q*p) ∧
      |y| ≤ 18*h*|f| := by
  obtain ⟨f,y,hf,_,hl,hr,hy,ha⟩ := he
  refine ⟨f,y,_,rfl,(alloc_column M u v b k D f y).trans hf,
    ha hu.law hv.law hb.law hk.law,?_,hl,hr,hy⟩
  simp only [rowAllocation,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    hu.2,hv.2,hb.2,hk.2]
  ring


theorem launch_realized {H₀ : ℝ → ℝ} {w : ℝ} {P : ℕ} {h A B σ q p D : ℝ} {T : GasMatrix}
    (hcut : IsCutProfile H₀) (hw : 0 < w) (hr : w ≤ launchResolution P)
    (c : ℝ) (Y : Fin P → ℝ) (e : Fin (launchSize w) → ι)
    (M : ι → GasMatrix) (l i r : ι) :
    let W := launchWeight H₀ w (launchGrid w c) Y
    RowSolved h A B σ q p D (M l) (∑ j, W j • M (e j)) (M i) (M r) T →
    ∃ f y : ℝ, ∃ F : ι → ℝ, F = rowAllocation (atomSplit l) (sendSplit e W)
      (atomSplit i) (atomSplit r) D f y ∧
      sumColumn M F = T ∧ AllocatedPair h B q p F ∧
      (∑ i, F i) = 2*f+y ∧ A/(12*h)*(q*p) ≤ σ*f ∧ σ*f ≤ 2*B/h*(q*p) ∧
      |y| ≤ 18*h*|f| := by
  intro W he
  apply RowSolved.realized M (atom_full l) (launch_full hcut hw hr c Y e)
    (atom_full i) (atom_full r)
  rw [atom_column,send_column,atom_column,atom_column]
  exact he

end Glass
