import BoxCoordinates12
import BackFixed12
import FreeCoeff12

/-! On the whole compact product, read the same continuous paths and
masses used for the reverse update. Form the base allocation from the
actual forward samples and take the continuous maximum in (9.3). -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology NNReal
namespace Glass.Reverse12.Weighted.RateMap
open Rank
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {X κ : Type} [TopologicalSpace X] [Fintype κ]
  {H B b c : ℝ} {R : ℝ≥0} {L n k N : ℕ}
  {H₀ φ : ℝ → ℝ} {Z : ℕ → ℝ} {i : ℕ → κ}
  {p : X → ↥(box L κ (Tags ((n+1)*k)) H B R)}
  {u : X → Fin (n+1) → ℝ × ℝ}

def meshInput (k : ℕ) (u : X → Fin (n+1) → ℝ × ℝ) (c b : ℝ) (v : X)
    (r : Tags ((n+1)*k)) :=
  meshWeights k c b (meanJumps (u v)) (r.cast (Nat.mul_assoc _ _ _).symm)

omit [TopologicalSpace X] in
theorem meshInput_nonneg (hc : 0 < c) (hb : 0 < b) (v : X) (r : Tags ((n+1)*k)) :
    0 ≤ meshInput k u c b v r := by
  unfold meshInput meshWeights meshWeight
  apply Finset.sum_nonneg
  intro j _
  split <;> positivity

theorem meshInput_continuous (k : ℕ) (c b : ℝ) (hu : Continuous u) :
    Continuous (meshInput k u c b) :=
  continuous_pi fun _r => (continuous_apply _).comp ((mesh_means_continuous n k c b).comp hu)

def boxPrincipal (hh : 0 ≤ H) (i : ℕ → κ) (p : X → ↥(box L κ (Tags ((n+1)*k)) H B R))
    (v : X) (s : ℝ) (j : ℕ) := (readBox hh p v s).1.2 (i j)

def boxMass (hh : 0 ≤ H) (p : X → ↥(box L κ (Tags ((n+1)*k)) H B R))
    (v : X) (s : ℝ) (j : Fin L) := (readBox hh p v s).2.1 (la j)

def boxLeft (hh : 0 ≤ H) (p : X → ↥(box L κ (Tags ((n+1)*k)) H B R))
    (v : X) (s : ℝ) := (readBox hh p v s).1.1

def boxWeights (hh : 0 ≤ H) (hN : 0 < N) (Z : ℕ → ℝ) (H₀ φ : ℝ → ℝ) (i : ℕ → κ)
    (p : X → ↥(box L κ (Tags ((n+1)*k)) H B R)) (u : X → Fin (n+1) → ℝ × ℝ)
    (c b : ℝ) :=
  updateWeight hN Z (boxPrincipal hh i p) H₀ φ H (meshWidth 0 ((n+1)*k))
    (meshCenter ((n+1)*k)) (boxMass hh p) (boxLeft hh p) (meshInput k u c b)

theorem boxWeights_spec (hh : 0 ≤ H) (hN : 0 < N) (Z : ℕ → ℝ) (hk : 0 < k)
    (hc : 0 < c) (hb : 0 < b) (hcut : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (i : ℕ → κ) (hp : Continuous p) (hu : Continuous u) :
    let W := boxWeights hh hN Z H₀ φ i p u c b
    Continuous W ∧ (∀ v r, 0 ≤ W v r) ∧
    (∀ v, ∀ r : Fin (10*(n+1)*k), meshWeights k c b (meanJumps (u v)) r ≤
      W v (r.cast (Nat.mul_assoc _ _ _))) ∧
    ∀ v r, ∃ t ∈ Icc 0 H, W v r = meshInput k u c b v r +
      meshWidth 0 ((n+1)*k) * weightedPairs hN Z (boxPrincipal hh i p) H₀ φ
        (meshWidth 0 ((n+1)*k)) (meshCenter ((n+1)*k) r) (boxMass hh p) (boxLeft hh p) v t ∧
      ∀ s ∈ Icc 0 H, meshWidth 0 ((n+1)*k) * weightedPairs hN Z (boxPrincipal hh i p) H₀ φ
        (meshWidth 0 ((n+1)*k)) (meshCenter ((n+1)*k) r) (boxMass hh p) (boxLeft hh p) v s ≤ W v r := by
  intro W
  have h := read_cont hh hp
  have hw := mesh_width_pos 0 (show 0 < (n+1)*k by positivity)
  obtain ⟨hW,hmax⟩ := updateWeight_spec (P := boxPrincipal hh i p)
    (m := boxMass hh p) (Xₐ := boxLeft hh p) hN Z (meshCenter ((n+1)*k)) hh hw hcut hφ
    (fun j _ _ => ((continuous_apply (i j)).comp h.fst.snd).continuousOn)
    (fun j => ((continuous_apply (la j)).comp h.snd.fst).continuousOn)
    (fun j => ((continuous_apply j).comp h.fst.fst).continuousOn)
    (fun v t _ j => (((p v).property.2.1 (la j)).1 (projIcc 0 H hh t)).1)
    (meshInput_continuous k c b hu)
  refine ⟨hW,fun v r => (meshInput_nonneg hc hb (u := u) v r).trans (hmax v r).1,?_,?_⟩
  · intro v r
    exact (hmax v (r.cast (Nat.mul_assoc _ _ _))).1
  intro v r
  obtain ⟨t,ht,he,hall⟩ := (hmax v r).2
  exact ⟨t,ht,he,fun s hs => (le_add_of_nonneg_left
    (meshInput_nonneg hc hb (u := u) v r)).trans (hall s hs)⟩



variable {v : X} {s y : ℝ} {e : Fin L ≃ Fin L} {hh : 0 ≤ H} {hN : 0 < N}
    {a : TrialBand (Fin L) .a H}

omit [TopologicalSpace X] in
theorem box_density (Z : ℕ → ℝ) (i : ℕ → κ) (y : ℝ) (hh : 0 ≤ H) (hN : 0 < N)
    (hk : 0 < k) (hcut : IsCutProfile H₀) (hs : s ∈ Icc 0 H)
    (hm : ∀ t ∈ Icc 0 H, ∀ j, boxMass hh p v t (e j) = a.m j t)
    (hx : ∀ t ∈ Icc 0 H, ∀ j, boxLeft hh p v t (e j) = a.X j t)
    (hshared : SharedSpeed a H₀ (meshWidth 0 ((n+1)*k))) :
    weightedPairs hN Z (boxPrincipal hh i p) H₀ φ (meshWidth 0 ((n+1)*k)) y
      (boxMass hh p) (boxLeft hh p) v s =
    (((theta hN Z (boxPrincipal hh i p v s) y)^8)⁻¹)^2 *
      bandCost a H₀ φ (meshWidth 0 ((n+1)*k)) y s := by
  have hw := mesh_width_pos 0 (show 0 < (n+1)*k by positivity)
  have h0 := left_mem_Icc.mpr hh
  have he : boxLeft hh p v 0 ∘ e = (fun j => a.X j 0) := funext (hx 0 h0)
  rw [weightedPairs_sorted (m := boxMass hh p) (Xₐ := boxLeft hh p) (y := y) (φ := φ)
    hN Z (boxPrincipal hh i p) v s hcut hw e (by rw [he]; exact hshared.1) (by
    intro j l h
    rw [he] at h
    rw [hx s hs,hx s hs,hx 0 h0,hx 0 h0]
    exact a.group_spacing hcut hw hs h (hshared.2.2 j l))]
  simp only [he,bandCost,cellCostDensity,Function.comp_apply,hx s hs,hm s hs,multiplier]

variable {γ σ C K α h c₀ G : ℝ}
    {F : MeshRun (Fin L) κ (Tags ((n+1)*k)) ((n+1)*k) 0 H}
    {S : Finset κ} {J : Finset (Fin L)} {M : Schedule H ((n+1)*k) S J}
    {D : Fin L → κ → ℝ}

theorem box_assigned (hh : 0 ≤ H) (hN : 0 < N) (hk : 0 < k)
    (hc : 0 < c) (hcut : IsCutProfile H₀) (hp : Continuous p) (hu : Continuous u)
    (e : Fin L ≃ Fin L) (i : ℕ → κ) (v : X)
    (hf : Fixed γ (4*b) F H₀ φ (Equiv.refl _) S (meshCenter ((n+1)*k)) J M D)
    (ho : F.Observables γ)
    (hv : ∀ t ∈ Ico 0 H, ∀ l, F.v t (la l) ∈ Icc (1/2:ℝ) (3/2))
    (hm : ∀ t ∈ Icc 0 H, ∀ j, boxMass hh p v t (e j) = F.a.m j t)
    (hx : ∀ t ∈ Icc 0 H, ∀ j, boxLeft hh p v t (e j) = F.a.X j t) :
    let W := boxWeights hh hN Z H₀ φ i p u c b v
    let P := boxPrincipal hh i p v
    Bounds b σ (∑ r, W r) C K (amountCoeff γ h c₀ G)⁻¹ α (meshWidth 0 ((n+1)*k)) →
    (∀ r, ∃ R B : ℝ → ℝ,
      CellRun γ h c₀ G H (meshWidth 0 ((n+1)*k)) b σ (∑ q, W q) (W r) (meshCenter ((n+1)*k) r)
        N Z (fun j t => P t j) φ (F.k.m r) R B) →
    AssignedGrid γ F H₀ φ (Equiv.refl _) (meshCenter ((n+1)*k)) N Z P W b σ C K α h c₀ G ∧
    ∀ r : Fin (10*(n+1)*k), meshWeights k c b (meanJumps (u v)) r ≤
      W (r.cast (Nat.mul_assoc _ _ _)) := by
  intro W P hbudget hcell
  obtain ⟨_,hw,hbase,hmax⟩ := boxWeights_spec hh hN Z hk hc hbudget.strength hcut
    hf.plan.kernel i hp hu
  have hflow := hf.path.flow hh hbudget.width ho hf.motion
  have hspeed := M.shared hf.targets.some hh hf.mesh hf.fine hcut hf.ordered hf.waves hflow
  refine ⟨⟨hf.mesh,hN,fun _ => rfl,hw v,hbudget,
    fun t ht l => (hv t ⟨ht.1.le,ht.2⟩ l).1,?_,hcell⟩,hbase v⟩
  intro r t ht
  obtain ⟨s,_,_,hs⟩ := hmax v r
  have ht' := Ioo_subset_Icc_self ht
  have ht₀ := hs t ht'
  rw [box_density (φ := φ) Z i _ hh hN hk hcut ht' hm hx hspeed,← mul_assoc] at ht₀
  exact ht₀

end Glass.Reverse12.Weighted.RateMap
