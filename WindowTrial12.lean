import WholeLine12
import Next.AnchoredCompact

/-! Restrict the actual whole-line trajectories to any translated
observation interval. The tail state for the estimates remains the
left state at spatial minus infinity. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.Cauchy12
open New12 Initial12 Evolution12
variable {γ X H A D V M ε δ B e : ℝ} {K : Set Point} {U : Path}

def observe (z : ℝ) (U : Path) : Path := fun t x => U t (x+z)

def moveRow (z : ℝ) (a : SlabData) : SlabData :=
  {a with a := fun i => a.a i-z}

theorem move_pos (z t : ℝ) (a : SlabData) :
    slabPos (moveRow z a) t = fun i => slabPos a t i - z := by
  funext i
  change a.a i-z+a.s i*t = a.a i+a.s i*t-z
  ring

theorem move_profile (z t x : ℝ) (a : SlabData) :
    slabProfile γ (moveRow z a) t x = slabProfile γ a t (x+z) := by
  unfold slabProfile
  apply congrArg (slabState γ a)
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [move_pos,sub_le_iff_le_add]
  have right (j : Fin a.m) : j ∈ Finset.univ.filter (fun k : Fin a.m => slabPos a t k ≤ x+z) ↔
      slabPos a t j ≤ x+z := by simp
  exact (right i).symm

theorem observe_trial (hu : Actual γ X H δ B K U) (z L : ℝ) :
    0 ≤ δ ∧ 0 ≤ B ∧ AnchoredTrial γ L 8 δ H (min B H) 2 K (reference γ) (observe z U) := by
  obtain ⟨G,ι,fi,de,C,M,m,r,hr,hm,he⟩ := hu
  have he₀ (f : SliceFront) : 0 ≤ f.extra := by cases f <;> simp [SliceFront.extra]
  have hB := (Finset.sum_nonneg (fun i _ => he₀ ((G.b 0).f i))).trans
    (he.2.2.2.2 0 (Nat.zero_le _)).2.2.2.1
  refine ⟨he.1,hB,he.1,G.N+1,G.t,he.2.1,he.2.2.1,he.2.2.2.1,?_⟩
  intro k hk
  obtain ⟨ha,hf,hp,hb,hl,_,hs,_⟩ := he.2.2.2.2 k (Nat.le_of_lt_succ hk)
  have hex : (∑ i, ((G.b k).f i).extra) ≤ H := by
    refine le_trans ?_ ((r.mass_bounds k (Nat.le_of_lt_succ hk)).1.trans (hr.trans hm))
    exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (by
      cases (G.b k).f i <;> simp [SliceFront.physicalMass])
  refine ⟨moveRow z (G.b k),?_,hf,hp.trans hm,le_min hb hex,hl,hs⟩
  intro t ht
  obtain ⟨hn,hU⟩ := ha t ht
  constructor
  · intro i j hij
    rw [move_pos]
    exact sub_le_sub (hn hij) le_rfl
  refine Eventually.of_forall fun x => ?_
  rw [observe,hU,move_profile]

end Glass.Cauchy12
