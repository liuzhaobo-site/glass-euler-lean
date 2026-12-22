import Paper.Sections.DyadicTableEmbed
import Paper.Sections.LaunchTableRows

/-! §§8.1, 9.1. Construct the common d index set before solving the
evolution. A batch contains the 10N mesh centres as well as the two
tails required by the extended launch grid on [-1,2]. -/
noncomputable section
open Set Filter
open scoped Classical Topology
namespace Glass

abbrev TrialLabels (H : ℝ) (N n : ℕ) := DyadicLabel N n ⊕ LaunchSlot H N

namespace TrialLabels

def embed (H : ℝ) (N n : ℕ) : DyadicLabel N n ↪ TrialLabels H N n :=
  Function.Embedding.inl

variable {H : ℝ} {N n : ℕ}

theorem ordinary (n : ℕ) (q : LaunchSlot H N) :
    Sum.inr q ∉ DyadicLabel.principals (embed H N n) := by
  intro h
  obtain ⟨a,_,ha⟩ := Finset.mem_map.mp h
  exact Sum.inl_ne_inr ha

def table (H : ℝ) (N n : ℕ) :
    LaunchTable H N (DyadicLabel.principals (embed H N n)) where
  grid := Equiv.ofBijective (fun q => ⟨Sum.inr q,ordinary n q⟩) (by
    constructor
    · intro q r he
      exact Sum.inr.inj (congrArg Subtype.val he)
    · rintro ⟨a|q,h⟩
      · exact False.elim (h (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩))
      · exact ⟨q,rfl⟩)

theorem card (H : ℝ) (N n : ℕ) :
    Fintype.card (TrialLabels H N n) =
      Fintype.card (DyadicLabel N n) + ⌈H/meshWidth 0 N⌉₊ * (24*N) := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem slot_spec (n : ℕ) (q : LaunchSlot H N) :
    (table H N n).time (Sum.inr q) = launchTime q.1 ∧
    (table H N n).center (Sum.inr q) = launchCenter N q.2 := by
  have hh : Sum.inr q = ((table H N n).grid q).val := rfl
  rw [hh]
  have hi := ((table H N n).grid q).property
  rw [LaunchTable.time,LaunchTable.center,dite_eq_left hi,dite_eq_left hi,
    Subtype.coe_eta,Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

def cells (H : ℝ) (N n : ℕ) :
    (LaunchBatch H N × Fin (10*N)) ↪ TrialLabels H N n where
  toFun p := Sum.inr (p.1,⟨7*N+p.2.val,by omega⟩)
  inj' := by
    rintro ⟨j,u⟩ ⟨k,v⟩ he
    have h := Prod.mk.inj (Sum.inr.inj he)
    exact Prod.ext h.1 (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h.2)))

theorem cells_spec (n : ℕ) (j : LaunchBatch H N) (u : Fin (10*N)) :
    cells H N n (j,u) ∉ DyadicLabel.principals (embed H N n) ∧
    (table H N n).time (cells H N n (j,u)) = launchTime j ∧
    (table H N n).center (cells H N n (j,u)) = meshCenter N u := by
  let q : LaunchSlot H N := (j,⟨7*N+u.val,by omega⟩)
  have hN : 0 < N := by have := u.isLt; omega
  refine ⟨ordinary n q,(slot_spec n q).1,(slot_spec n q).2.trans ?_⟩
  simp only [launchCenter,q,meshCenter,meshEdge,meshWidth]
  push_cast
  field_simp
  ring

theorem principal_bound {κ : Type} (e : DyadicLabel N n ↪ κ) :
    Fintype.card (DyadicLabel.principals e) ≤ ∑ j : Fin (n+1), 4 * 2^j.val := by
  rw [Fintype.card_coe,DyadicLabel.principals,Finset.card_map]
  have h : MapsTo (DyadicLabel.level (n:=n) (N:=N))
      (↑(Finset.univ : Finset (DyadicLabel N n))) (↑(Finset.univ : Finset (Fin (n+1)))) :=
    fun _ _ => Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise h]
  exact Finset.sum_le_sum fun j _ => DyadicLabel.count N j

theorem eventually_fine (H : ℝ) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2^n ≤ N ∧ meshWidth 0 N ∈ Ioc (0:ℝ) (1/16) ∧
      meshWidth 0 N ≤ launchResolution (Fintype.card (DyadicLabel.principals (embed H N n))) := by
  let B := ∑ j : Fin (n+1), 4 * (2:ℕ)^j.val
  have hw : Tendsto (fun N : ℕ => meshWidth 0 N) atTop (𝓝 0) := by
    simpa [meshWidth] using (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 8))
  filter_upwards [eventually_ge_atTop (2^n),
    hw.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16)),
    hw.eventually (gt_mem_nhds (launchResolution_pos B))] with N hN h hB
  have hpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hc : Fintype.card (DyadicLabel.principals (embed H N n)) ≤ B :=
    principal_bound (embed H N n)
  refine ⟨hN,⟨mesh_width_pos 0 hpos,h.le⟩,hB.le.trans ?_⟩
  unfold launchResolution
  exact pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (by positivity) (by gcongr)) _

end TrialLabels
end Glass
