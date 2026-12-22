import Paper.Sections.SortedStep

/-! §8.4. Compactness includes the external weights. Each sorting region
has its own continuous coordinates, including on faces with tied centres. -/
noncomputable section
open Set
namespace Glass.LeafTable
variable {H c b : ℝ} {N n : ℕ}

theorem compact_weights (N : ℕ) (c b : ℝ) : CompactSpace (Weights N c b) := by
  let d := fun _ : Fin (10*N) => Real.sqrt (meshWidth 0 N)
  have he : {w | BaseWeights 0 N c b w} =
      (Icc 0 d ∩ {w | (∑ i, w i) ≤ c*b^6}) := by
    ext w
    change ((∀ i, 0 ≤ w i ∧ w i ≤ d i) ∧ _) ↔
      (((∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ d i)) ∧ _)
    rw [forall_and]
    rfl
  apply isCompact_iff_compactSpace.mp
  change IsCompact {w | BaseWeights 0 N c b w}
  rw [he]
  exact isCompact_Icc.inter_right
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem compact_branch (hH : 0 ≤ H) (hb : 0 < b) (c : ℝ) (σ : Order H N n) :
    CompactSpace (Branch c b σ) := by
  letI := compact_weights N c b
  letI := isCompact_iff_compactSpace.mp
    (slot_spec (slots H N n) (n+1) (Fin (10*N)) hH hb c).1
  exact isCompact_iff_compactSpace.mp (chamber_closed σ).isCompact

def leftStart (σ : Order H N n) (x : Branch c b σ) (i : Fin (count H N n)) :=
  x.val.2.val.1.1 (σ i)

def leftBalance (σ : Order H N n) (x : Branch c b σ) (i : Fin (count H N n)) :=
  mass H N n x.val.2.val (σ i)

theorem continuous_leftStart (σ : Order H N n) : Continuous (leftStart (c:=c) (b:=b) σ) := by
  apply continuous_pi
  intro i
  exact (continuous_apply (σ i)).comp
    (continuous_subtype_val.comp continuous_subtype_val.snd).fst.fst

theorem continuous_leftBalance (σ : Order H N n) :
    Continuous (leftBalance (c:=c) (b:=b) σ) := by
  apply continuous_pi
  intro i
  exact (continuous_apply (σ i)).comp
    ((continuous_mass H N n).comp (continuous_subtype_val.comp continuous_subtype_val.snd))

end Glass.LeafTable
