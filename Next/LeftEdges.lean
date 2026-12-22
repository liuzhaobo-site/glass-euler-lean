import Next.Snapshot
import Paper.Sections.CutEvolution
import Paper.Sections.WaveMotion

/-! §§7.2, 8.1, 8.4. Envelope endpoints and group masses with the
partition held fixed, including empty rows of arbitrary cut patterns. -/
noncomputable section
open Set
open scoped NNReal Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {L : ℕ}

def leftEdge (w : ℝ) (P : CutPattern L) (X : Fin L → ℝ) (l : Fin L) :=
  sInf (range fun i : {j // P l j} => X i - w^5)

def rightEdge (w : ℝ) (P : CutPattern L) (X : Fin L → ℝ) (l : Fin L) :=
  sSup (range fun i : {j // P l j} => X i + w^5)

def blockMass (P : CutPattern L) (m : Fin L → ℝ) (l : Fin L) :=
  ∑ i, if P l i then max (m i) 0 else 0

theorem leftEdge_lip (w : ℝ) (P : CutPattern L) (l : Fin L) :
    LipschitzWith 1 (fun X => leftEdge w P X l) := by
  apply LipschitzWith.of_le_add
  intro X Y
  unfold leftEdge
  cases isEmpty_or_nonempty {j // P l j} with
  | inl he =>
    rw [range_eq_empty,range_eq_empty]
    exact le_add_of_nonneg_right dist_nonneg
  | inr hn =>
    apply sub_le_iff_le_add.mp
    apply le_csInf (range_nonempty _)
    rintro _ ⟨i,rfl⟩
    have h := csInf_le (finite_range (fun j : {k // P l k} => X j - w^5)).bddBelow
      (mem_range_self i)
    have hd := dist_le_pi_dist X Y i.val
    rw [Real.dist_eq] at hd
    linarith only [h,(abs_le.mp hd).2]

theorem rightEdge_lip (w : ℝ) (P : CutPattern L) (l : Fin L) :
    LipschitzWith 1 (fun X => rightEdge w P X l) := by
  apply LipschitzWith.of_le_add
  intro X Y
  unfold rightEdge
  cases isEmpty_or_nonempty {j // P l j} with
  | inl he =>
    rw [range_eq_empty,range_eq_empty]
    exact le_add_of_nonneg_right dist_nonneg
  | inr hn =>
    apply csSup_le (range_nonempty _)
    rintro _ ⟨i,rfl⟩
    have h := le_csSup (finite_range (fun j : {k // P l k} => Y j + w^5)).bddAbove
      (mem_range_self i)
    have hd := dist_le_pi_dist X Y i.val
    rw [Real.dist_eq] at hd
    linarith only [h,(abs_le.mp hd).2]

theorem blockMass_bounds (P : CutPattern L) (m : Fin L → ℝ) (l : Fin L) :
    blockMass P m l ∈ Icc 0 (∑ i, max (m i) 0) := by
  unfold blockMass
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    split
    · exact le_max_right _ _
    · exact le_rfl
  · refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    · exact le_max_right _ _

theorem blockMass_sub_le (P : CutPattern L) (m m' : Fin L → ℝ) (l : Fin L) :
    |blockMass P m l - blockMass P m' l| ≤ ∑ i, |m i - m' i| := by
  unfold blockMass
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : P l i
  · simpa only [ite_eq_left hi] using abs_max_sub_max_le_abs (m i) (m' i) 0
  · simpa only [ite_eq_right hi,sub_self,abs_zero] using abs_nonneg (m i - m' i)

variable {H : ℝ} {N n : ℕ} {φ : ℝ → ℝ} {v : ℝ → EState H N n} {K : ℝ≥0}

theorem assembled_edges (γ : ℝ) (H₀ : ℝ → ℝ)
    (hl : LipschitzOnWith K v (Icc 0 H)) (hs : AcousticPaths H N n v)
    (hφ : IsLeafKernel φ) (hw : 0 < meshWidth 0 N) (Q : Allocation H N n) (U : Path)
    (t : ℝ) (l : Fin (count H N n)) :
    let F := assemble γ H₀ hl hs hφ hw Q U
    let w := meshWidth 0 N
    let P := pattern H₀ w (v 0).1.1 t
    leftEdge w P (v t).1.1 l = waveLeft F.a H₀ w t l ∧
    rightEdge w P (v t).1.1 l = waveRight F.a H₀ w t l ∧
    blockMass P (fun i => (v t).2.1 (la i)) l = waveMass F.a H₀ w t l := by
  intro F w P
  refine ⟨rfl,rfl,?_⟩
  unfold blockMass waveMass activeMass
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : P l i
  · rw [ite_eq_left hi,ite_eq_left (show 0 < groupWeight H₀ w (fun j => F.a.X j 0) t l i from hi)]
    rfl
  · rw [ite_eq_right hi,ite_eq_right (show ¬0 < groupWeight H₀ w (fun j => F.a.X j 0) t l i from hi)]

end Glass.LeafTable
