import Solution12
import Splice12
import Next.CutoffMass

/-! Finite histories for the forward Euler step. No path, recorded trial,
global row budgets, or shock inheritance graph enter the local data. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Glass.Evolution12
open New12

variable {γ δ S : ℝ} {K : Set (ℝ × ℝ × ℝ)} {G : FrontHistory}

/-- A polygonal front row has no inversion in its interior if there is
none on its two faces. This also covers zero-duration flights. -/
theorem between_faces {b : SlabData} {l r : ℝ}
    (hl : Monotone (slabPos b l)) (hr : Monotone (slabPos b r))
    (t : ℝ) (ht : t ∈ Icc l r) : Monotone (slabPos b t) := by
  intro i j hij
  have h₁ := hl hij
  have h₂ := hr hij
  unfold slabPos at *
  rcases le_total (b.s i) (b.s j) with h|h
  · linarith only [h₁,mul_le_mul_of_nonneg_left (sub_nonneg.mpr ht.1) (sub_nonneg.mpr h)]
  · linarith only [h₂,mul_le_mul_of_nonneg_left (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]

/-- Match only consecutive faces. By induction through coincident events
this suffices to define a single right-continuous spatial representative. -/
theorem stitch (ht : MonotoneOn G.t (Iic (G.N+1)))
    (he : ∀ k < G.N, slabProfile γ (G.b k) (G.t (k+1)) =
      slabProfile γ (G.b (k+1)) (G.t (k+1))) :
    ∃ F : Path, ∀ k ≤ G.N, ∀ t ∈ Icc (G.t k) (G.t (k+1)),
      F t = slabProfile γ (G.b k) t := by
  classical
  let live (t : ℝ) (k : ℕ) := k ≤ G.N ∧ t ∈ Icc (G.t k) (G.t (k+1))
  have agree (t : ℝ) (k j : ℕ) (hk : live t k) (hj : live t j) (h : k ≤ j) :
      slabProfile γ (G.b k) t = slabProfile γ (G.b j) t := by
    induction j,h using Nat.le_induction with
    | base => rfl
    | succ j h ih =>
      have hn := hj.1
      have hst : G.t (k+1) ≤ G.t (j+1) :=
        ht (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega)
      have htj : t = G.t (j+1) := le_antisymm (hk.2.2.trans hst) hj.2.1
      have hle : G.t j ≤ G.t (j+1) :=
        ht (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega)
      have hu : live t j := ⟨by omega,hle.trans htj.ge,htj.le⟩
      exact (ih hu).trans (by rw [htj]; exact he j hn)
  let F : Path := fun t => if h : ∃ k, live t k then
    slabProfile γ (G.b (Classical.choose h)) t else 0
  refine ⟨F,?_⟩
  intro k hk t h
  have h₀ : live t k := ⟨hk,h⟩
  have hex : ∃ j, live t j := ⟨k,h₀⟩
  rw [show F t = slabProfile γ (G.b (Classical.choose hex)) t by simp [F,hex]]
  rcases le_total (Classical.choose hex) k with h'|h'
  · exact agree _ _ _ (Classical.choose_spec hex) h₀ h'
  exact (agree _ _ _ h₀ (Classical.choose_spec hex) h').symm

def size (f : SliceFront) := f.physicalMass + f.extra

def family : SliceFront → Fin 4
  | .wave _ i _ => i.castSucc
  | .auxiliary _ => 3

def shock : SliceFront → Option Bool
  | .wave _ i σ => if i = 1 ∨ 0 ≤ σ then none else some (decide (i = 2))
  | .auxiliary _ => none

theorem shock_eq (f : SliceFront) (d : Bool) :
    FrontHistory.directedShock f d = if shock f = some d then size f else 0 := by
  cases f with
  | auxiliary e => simp [FrontHistory.directedShock,SliceFront.shockMass,shock]
  | wave p i σ =>
    by_cases h : 0 ≤ σ
    · simp [FrontHistory.directedShock,SliceFront.shockMass,shock,h]
    have h' := lt_of_not_ge h
    by_cases hi : i = 1
    · simp [FrontHistory.directedShock,SliceFront.shockMass,shock,hi]
    simp [FrontHistory.directedShock,SliceFront.shockMass,shock,h,hi,
      max_eq_left (neg_nonneg.mpr h'.le),size,SliceFront.physicalMass,SliceFront.extra,
      abs_of_neg h']

theorem shock_family {f : SliceFront} {d : Bool} (h : shock f = some d) :
    family f = if d then 2 else 0 := by
  cases f with
  | auxiliary => simp [shock] at h
  | wave p i σ =>
    fin_cases i <;> cases d <;> simp [shock,family] at h ⊢

theorem sizes (f : SliceFront) : 0 ≤ size f ∧ f.physicalMass ≤ size f ∧ f.extra ≤ size f ∧
    (f.left ≠ 0 → family f = 0 ∧ |f.left| ≤ size f) ∧
    (f.right ≠ 0 → family f = 2 ∧ |f.right| ≤ size f) ∧
    (f.extra ≠ 0 → family f = 3) := by
  cases f with
  | auxiliary => simp [size,SliceFront.physicalMass,SliceFront.extra,SliceFront.left,
      SliceFront.right,family]
  | wave p i σ =>
    fin_cases i <;> simp [size,SliceFront.physicalMass,SliceFront.extra,SliceFront.left,
      SliceFront.right,family]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {C X : ℝ}

/-- Local input for a finite prefix of splices. The magnitude
of each front is read from all its occupants. A surviving portion keeps
its acoustic sign; neither a stopping graph nor a mass cap is given. -/
structure Run (G : FrontHistory) (ι : Type) [Fintype ι] [DecidableEq ι]
    (γ X δ C S : ℝ) (K : Set (ℝ × ℝ × ℝ)) (m : ℕ) where
  tr : Trace ι G.N
  w : ι → ℝ
  gen : ι → ℕ
  tag : ι → Option Bool
  nonneg : ∀ i, 0 ≤ w i
  coeff : 0 ≤ C
  small : 8*C*tr.order.stock w 0 ≤ 1
  born : ∀ i, tr.birth i ≤ G.N
  zero : ∀ i, tr.birth i = 0 → gen i = 0
  cutoff : ∀ i, tr.family i = 3 → m+1 ≤ gen i
  growth : ∀ k < G.N, ∀ i, tr.birth i = k+1 → ∀ l ∈ tr.L k, ∀ r ∈ tr.R k,
    gen i ≤ max (gen l) (gen r) + 1
  cost : ∀ k < G.N, (∑ i with tr.birth i = k+1, w i) ≤
    C * (∑ i ∈ tr.L k, w i) * (∑ j ∈ tr.R k, w j)
  valid : ∀ k ≤ G.N, ∀ i, tr.birth i ≤ k → k < tr.death i → tr.order.pos k i < (G.b k).m
  aligned : ∀ k ≤ G.N, ∀ j : Fin (G.b k).m, ∀ i, tr.birth i ≤ k → k < tr.death i →
    tr.order.pos k i = j.val →
      tr.family i = family ((G.b k).f j) ∧ tag i = shock ((G.b k).f j)
  exactSize : ∀ k ≤ G.N, ∀ j : Fin (G.b k).m,
    size ((G.b k).f j) = ∑ i ∈ occupants tr.s tr.birth tr.death tr.start k j.val, w i
  time : MonotoneOn G.t (Iic (G.N+1))
  start : G.t 0 = 0
  stop : G.t (G.N+1) ≤ 8
  faces : ∀ k ≤ G.N, Monotone (slabPos (G.b k) (G.t k)) ∧
    Monotone (slabPos (G.b k) (G.t (k+1)))
  matchRow : ∀ k < G.N, slabProfile γ (G.b k) (G.t (k+1)) =
    slabProfile γ (G.b (k+1)) (G.t (k+1))
  matchPos : ∀ k < G.N, ∀ j : Fin (G.b k).m, (tr.s k).fits j.val →
    G.position (k+1) (G.t (k+1)) ((tr.s k).shift j.val) = slabPos (G.b k) (G.t (k+1)) j
  window : ∀ i, tr.birth i = 0 → 0 < tr.death i →
    G.position 0 (G.t 0) (tr.start i) ∈ Icc 0 X
  accuracy : ∀ k ≤ G.N, ∀ j, ((G.b k).f j).OnRow γ δ S K
    ((G.b k).p j.val) ((G.b k).p (j.val+1)) ((G.b k).s j)
  tails : ∀ k ≤ G.N, (G.b k).p 0 = (0,0,entropy γ (reference γ)) ∧
    (G.b k).p (G.b k).m = (G.b k).p 0
  speed : ∀ k ≤ G.N, ∀ j, |(G.b k).s j| ≤ S ∧ SignedMotion ((G.b k).f j) ((G.b k).s j) ∧
    (family ((G.b k).f j) = 0 → (G.b k).s j ≤ -(3/4)) ∧
    (family ((G.b k).f j) = 2 → 3/4 ≤ (G.b k).s j)

namespace Run
variable (r : Run G ι γ X δ C S K m)

def occ (k j : ℕ) := occupants r.tr.s r.tr.birth r.tr.death r.tr.start k j

theorem mem_occ {k j : ℕ} {i : ι} :
    i ∈ r.occ k j ↔ r.tr.birth i ≤ k ∧ k < r.tr.death i ∧ r.tr.order.pos k i = j :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

theorem follow {k : ℕ} (hk : k < G.N) (i : ι)
    (hb : r.tr.birth i ≤ k) (hd : k+1 < r.tr.death i) :
    G.position (k+1) (G.t (k+1)) (r.tr.order.pos (k+1) i) =
      G.position k (G.t (k+1)) (r.tr.order.pos k i) := by
  have hi := r.valid k hk.le i hb (by omega)
  have he : r.tr.order.pos (k+1) i = (r.tr.s k).shift (r.tr.order.pos k i) := by
    simp only [Trace.order,site,ite_eq_left hb]
  rw [he,r.matchPos k hk ⟨_,hi⟩ (r.tr.valid k hk i hb hd)]
  simp [FrontHistory.position,hi]

def selected (d : Bool) (k : ℕ) (j : Fin (G.b k).m) :=
  (r.occ k j.val).filter (fun i => r.tag i = some d)

theorem shock_labels : G.ShockLabels r.tr.order r.w r.selected := by
  refine ⟨?_,?_,?_⟩
  · intro d k hk j
    rw [shock_eq]
    by_cases hs : shock ((G.b k).f j) = some d
    · have he : r.selected d k j = r.occ k j.val := by
        refine Finset.filter_true_of_mem ?_
        intro i hi
        obtain ⟨hb,hd,hp⟩ := (r.mem_occ).mp hi
        exact (r.aligned k hk j i hb hd hp).2.trans hs
      rw [he,ite_eq_left hs]
      exact r.exactSize k hk j
    have he : r.selected d k j = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
      obtain ⟨h,ht⟩ := Finset.mem_filter.mp hi
      obtain ⟨hb,hd,hp⟩ := (r.mem_occ).mp h
      exact hs ((r.aligned k hk j i hb hd hp).2.symm.trans ht)
    rw [he,ite_eq_right hs,Finset.sum_empty]
  · intro d k hk j i hi
    obtain ⟨h,ht⟩ := Finset.mem_filter.mp hi
    obtain ⟨hb,hd,hp⟩ := (r.mem_occ).mp h
    obtain ⟨hf,hs⟩ := r.aligned k hk j i hb hd hp
    exact ⟨hb,hd,hp,hf.trans (shock_family (hs.symm.trans ht))⟩
  intro d k hk j i hi hn
  obtain ⟨h,ht⟩ := Finset.mem_filter.mp hi
  obtain ⟨hb,hd,hp⟩ := (r.mem_occ).mp h
  have hb' := Nat.le_of_lt_succ (lt_of_le_of_ne hb hn)
  have hi' := r.valid k hk.le i hb' (by omega)
  refine ⟨⟨_,hi'⟩,?_,Finset.mem_filter.mpr ⟨(r.mem_occ).mpr ⟨hb',by omega,rfl⟩,ht⟩⟩
  have hj := (r.follow hk i hb' hd).symm
  rw [hp] at hj
  simpa [FrontHistory.position,hi',j.isLt] using hj

def total := 2*r.tr.order.stock r.w 0
def aux := (1/2:ℝ)^(m+1)*r.total

theorem total_nonneg : 0 ≤ r.total :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => r.nonneg i)

theorem mass_bounds (k : ℕ) (hk : k ≤ G.N) :
    (∑ j, size ((G.b k).f j)) ≤ r.total ∧
    (∑ j, ((G.b k).f j).extra) ≤ r.aux := by
  obtain ⟨ht,ha⟩ := r.tr.order.cutoff_mass r.w r.gen r.nonneg r.coeff r.small
    r.born r.zero r.cost r.growth
  constructor
  · refine le_trans ?_ ((r.tr.order.location_mass r.w r.nonneg k (G.b k).m
      Finset.univ).trans ht)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [r.exactSize k hk]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((r.mem_occ).mp hi).2.2⟩)
      (fun i _ _ => r.nonneg i)
  refine le_trans ?_ ((r.tr.order.location_mass r.w r.nonneg k (G.b k).m _).trans
    (ha (m+1)))
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases he : ((G.b k).f j).extra = 0
  · rw [he]
    exact Finset.sum_nonneg fun i _ => r.nonneg _
  have hs := sizes ((G.b k).f j)
  refine (hs.2.2.1.trans_eq (r.exactSize k hk j)).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => r.nonneg i)
  intro i hi
  obtain ⟨hb,hd,hp⟩ := (r.mem_occ).mp hi
  have hf := (r.aligned k hk j i hb hd hp).1.trans (hs.2.2.2.2.2 he)
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,r.cutoff i hf⟩,hp⟩

theorem active {k : ℕ} (hk : k ≤ G.N) (j : Fin (G.b k).m) (a : Fin 4)
    {x : ℝ} (h : x ≠ 0 → family ((G.b k).f j) = a ∧ x ≤ size ((G.b k).f j)) :
    x ≤ ∑ i ∈ r.tr.order.activeAt k j.val a, r.w i := by
  by_cases hx : x = 0
  · rw [hx]
    exact Finset.sum_nonneg fun i _ => r.nonneg _
  refine ((h hx).2.trans_eq (r.exactSize k hk j)).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => r.nonneg _)
  intro i hi
  obtain ⟨hb,hd,hp⟩ := (r.mem_occ).mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hb,hd,
    (r.aligned k hk j i hb hd hp).1.trans (h hx).1⟩

theorem evolves (hend : G.t (G.N+1) = 8) (hg : 1 < γ) (hδ : 0 ≤ δ) {M B : ℝ}
    (hM : r.total ≤ M) (hB : r.aux ≤ B) :
    ∃ F : Path, F 0 = slabProfile γ (G.b 0) 0 ∧
      G.Evolves γ δ M B S K (reference γ) F := by
  obtain ⟨F,hF⟩ := stitch r.time r.matchRow
  have h₁ : G.t 0 ≤ G.t 1 := r.time (Set.mem_Iic.mpr (by omega))
    (Set.mem_Iic.mpr (by omega)) (by omega)
  refine ⟨F,hF 0 (Nat.zero_le _) 0 ⟨r.start.le,r.start.ge.trans h₁⟩,hδ,r.time,r.start,hend,?_⟩
  intro k hk
  obtain ⟨hm,ha⟩ := r.mass_bounds k hk
  obtain ⟨hl,hr⟩ := r.faces k hk
  refine ⟨fun t ht => ⟨between_faces hl hr t ht,hF k hk t ht⟩, r.accuracy k hk,
    (Finset.sum_le_sum (fun j _ => (sizes _).2.1)).trans (hm.trans hM),
    ha.trans hB,?_,(r.tails k hk).2, fun j => (r.speed k hk j).1,
    fun j => (r.speed k hk j).2.1⟩
  rw [slabState,(r.tails k hk).1]
  exact train_zero hg

end Run

def WaveConstant (γ D : ℝ) (K : Set (ℝ × ℝ × ℝ)) : Prop :=
  0 < D ∧ ∀ i : Fin 3, ∀ p ∈ K, ∀ σ : ℝ, |σ| ≤ 1 →
    ‖spaceWave γ i σ p - p‖ ≤ D * |σ|

/-- Smallness of individual row states is deduced by summing the actual
coordinate increments from the left background, with no assumption on the
number of intervening waves. -/
theorem row_small {b : SlabData} {D V : ℝ}
    (hD : WaveConstant γ D K)
    (ha : ∀ j, (b.f j).OnRow γ δ S K (b.p j.val) (b.p (j.val+1)) (b.s j))
    (hp : b.p 0 = (0,0,entropy γ (reference γ)))
    (hs : (D+1)*(∑ j, size (b.f j)) ≤ V) :
    ∀ j, (b.f j).Small γ V := by
  have hpos := hD.1
  have htotal : (∑ j : Fin b.m, ‖b.p (j.val+1) - b.p j.val‖) ≤ V := by
    refine le_trans ?_ hs
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := ha j
    cases hf : b.f j with
    | auxiliary e =>
      rw [hf] at h
      rw [h.2.2.1,size,SliceFront.physicalMass,SliceFront.extra,zero_add]
      exact le_mul_of_one_le_left (norm_nonneg e) (by linarith)
    | wave p i σ =>
      rw [hf] at h
      rw [h.2.1,size,SliceFront.physicalMass,SliceFront.extra,add_zero]
      exact (hD.2 i _ h.2.2.1 σ h.2.2.2.2.1).trans
        (mul_le_mul_of_nonneg_right (lt_add_one _).le (abs_nonneg _))
  rw [Fin.sum_univ_eq_sum_range (fun j => ‖b.p (j+1) - b.p j‖)] at htotal
  intro j
  have hbase : ‖b.p j.val - b.p 0‖ ≤ V := by
    rw [← Finset.sum_range_sub b.p j.val]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono j.isLt.le) (fun i _ _ => norm_nonneg _)).trans htotal)
  have hj : size (b.f j) ≤ V := by
    have h := Finset.single_le_sum (f := fun i => size (b.f i)) (fun _ _ => (sizes _).1)
      (Finset.mem_univ j)
    exact h.trans ((le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => (sizes _).1)
      (show 1 ≤ D+1 by linarith)).trans hs)
  have h := ha j
  cases hf : b.f j with
  | auxiliary => trivial
  | wave p i σ =>
    rw [hf] at h hj
    simp only [size,SliceFront.physicalMass,SliceFront.extra,add_zero] at hj
    rw [hp,← h.1] at hbase
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,sub_zero,
      max_le_iff] at hbase
    exact ⟨hbase.1,hbase.2.2,hj⟩

namespace Run
variable (r : Run G ι γ X δ C S K m) {D A V M : ℝ}

/-- The only scale comparisons involve masses at the initial time. -/
def Initial (D A V M : ℝ) : Prop :=
  r.total ≤ M ∧ 4*r.tr.order.moving r.w 0 ≤ A ∧ (D+1+C)*r.total ≤ V

theorem labels (hD : WaveConstant γ D K) (h : r.Initial D A V M) :
    G.LabelHistory12 r.tr.order r.w γ X C A V := by
  obtain ⟨_,hA,hV⟩ := h
  have hc := r.coeff
  have hz := r.total_nonneg
  have hd := hD.1
  have ht : 0 ≤ r.tr.order.moving r.w 0 := Finset.sum_nonneg fun _ _ => r.nonneg _
  have hp : 0 ≤ A := (show 0 ≤ 4*r.tr.order.moving r.w 0 by positivity).trans hA
  refine ⟨r.nonneg,r.coeff,r.small,hA,?_,r.cost,?_,?_,?_,?_,?_,?_,?_,?_,⟨_,r.shock_labels⟩⟩
  · have hcv : C*r.total ≤ V := (mul_le_mul_of_nonneg_right
      (by linarith only [hd] : C ≤ D+1+C) hz).trans hV
    refine le_trans ?_ (mul_le_mul hA hcv (mul_nonneg hc hz) hp)
    unfold total
    exact le_of_eq (by ring)
  · intro k hk j
    exact r.active hk j 0 (fun h' => (sizes _).2.2.2.1 (abs_ne_zero.mp h'))
  · intro k hk j
    exact r.active hk j 2 (fun h' => (sizes _).2.2.2.2.1 (abs_ne_zero.mp h'))
  · intro k hk j
    exact r.active hk j 3 (fun h' => ⟨(sizes _).2.2.2.2.2 h',(sizes _).2.2.1⟩)
  · intro i hi
    change r.tr.family i = 3 at hi
    change 0 < r.tr.birth i
    have hh := r.cutoff i hi
    by_contra! h'
    have hz' := r.zero i (Nat.eq_zero_of_le_zero h')
    omega
  · intro k hk
    refine row_small hD (r.accuracy k hk) (r.tails k hk).1 ?_
    exact (mul_le_mul_of_nonneg_left (r.mass_bounds k hk).1 (by positivity : 0 ≤ D+1)).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) hz).trans hV)
  · intro i hb hd'
    exact r.window i hb hd'
  · intro k hk i hb hd'
    exact r.follow hk i hb hd'
  intro k hk i hb hd'
  have hv := r.valid k hk i hb hd'
  let j : Fin (G.b k).m := ⟨_,hv⟩
  have hf := (r.aligned k hk j i hb hd' rfl).1
  obtain ⟨hl,hr⟩ := (r.speed k hk j).2.2
  have he : G.velocity k (r.tr.order.pos k i) = (G.b k).s j := by
    simp [FrontHistory.velocity,hv,j]
  rw [he]
  exact ⟨fun h' => hl (hf.symm.trans h'),fun h' => hr (hf.symm.trans h')⟩

theorem tracking (hend : G.t (G.N+1) = 8) (hg : 1 < γ) (hδ : 0 ≤ δ) (hD : WaveConstant γ D K)
    (h : r.Initial D A V M) :
    ∃ F : Path, F 0 = slabProfile γ (G.b 0) 0 ∧
      New12.FiniteTracking γ X δ M ((1/2:ℝ)^(m+1)*M) S A V K (reference γ) F := by
  have haux : r.aux ≤ (1/2:ℝ)^(m+1)*M :=
    mul_le_mul_of_nonneg_left h.1 (by positivity)
  obtain ⟨F,hf,he⟩ := r.evolves hend hg hδ h.1 haux
  exact ⟨F,hf,G,ι,inferInstance,inferInstance,r.tr.L,r.tr.R,r.tr.order,r.w,C,he,r.labels hD h⟩

end Run

/-- No global evolution or preselected family of approximate solutions
is required. Time zero is compared directly on the first finite row. -/
def Resolved (γ X δ M S A V D : ℝ) (K : Set (ℝ × ℝ × ℝ))
    (m : ℕ) (g : Profile) (e : ℝ) : Prop :=
  ∃ (G : FrontHistory) (α : Type) (_ : Fintype α) (_ : DecidableEq α)
    (C : ℝ) (r : Run G α γ X δ C S K m),
    G.t (G.N+1) = 8 ∧ r.Initial D A V M ∧ l1 X (slabProfile γ (G.b 0) 0) g ≤ e

theorem resolved_tracking {M A V D e : ℝ} {g : Profile}
    (hg : 1 < γ) (hδ : 0 ≤ δ) (hD : WaveConstant γ D K)
    (h : Resolved γ X δ M S A V D K m g e) :
    ∃ F : Path, New12.FiniteTracking γ X δ M ((1/2:ℝ)^(m+1)*M)
      S A V K (reference γ) F ∧ l1 X (F 0) g ≤ e := by
  obtain ⟨_,_,_,_,_,r,hend,hr,he⟩ := h
  obtain ⟨F,hF,ht⟩ := r.tracking hend hg hδ hD hr
  exact ⟨F,ht,by rw [hF]; exact he⟩

/-- A finite prefix can end before eight. Only the cardinality certificate
for the chosen representatives enters the stopping argument; a change in
the label partition at the next collision is allowed. -/
structure Trial (γ X δ M S A V D : ℝ) (K : Set (ℝ × ℝ × ℝ))
    (m : ℕ) (g : Profile) (e : ℝ) where
  G : FrontHistory
  α : Type
  [fi : Fintype α]
  [de : DecidableEq α]
  C : ℝ
  r : Run G α γ X δ C S K m
  init : r.Initial D A V M
  approx : l1 X (slabProfile γ (G.b 0) 0) g ≤ e

attribute [local instance] Trial.fi Trial.de

variable {M A V D e : ℝ} {g : Profile}

def Extendible (γ X δ M S A V D : ℝ) (K : Set (ℝ × ℝ × ℝ))
    (m : ℕ) (g : Profile) (e : ℝ) : Prop :=
  let P := Trial γ X δ M S A V D K m g e
  ∃ (I J d : ℕ) (ok : P → Prop), (∃ u : P, ok u ∧ u.G.N = 0) ∧
    (∀ u : P, ok u → u.r.tr.Cutoff I J d) ∧
    ∀ u : P, ok u → u.G.t (u.G.N+1) < 8 → ∃ v : P, ok v ∧ v.G.N = u.G.N+1

theorem Extendible.resolve (h : Extendible γ X δ M S A V D K m g e) :
    Resolved γ X δ M S A V D K m g e := by
  obtain ⟨I,J,d,ok,h₀,cert,step⟩ := h
  by_contra hno
  have grow (n : ℕ) : ∃ u, ok u ∧ u.G.N = n := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      obtain ⟨u,hu,hn⟩ := ih
      have hh := lt_of_le_of_ne u.r.stop (fun he =>
        hno ⟨u.G,u.α,u.fi,u.de,u.C,u.r,he,u.init,u.approx⟩)
      obtain ⟨v,hv,hv'⟩ := step u hu hh
      exact ⟨v,hv,by rw [hv',hn]⟩
  obtain ⟨u,hu,hn⟩ := grow ((MeetingOrder.markerBound I J d)^2+1)
  have hh := u.r.tr.count (cert u hu)
  rw [hn] at hh
  exact Nat.not_succ_le_self _ hh

/-- From finite initial rows and a one-collision continuation rule to
the actual four-unit Cauchy solution with the time-six trial bounds.
The auxiliary error is constructed from the cutoff order. -/
theorem train_evolution {J R : ℝ}
    (hg : 1 < γ) (hk : IsCompact K) (hj : 1 ≤ J) (hr : 0 < R) :
    ∃ η C D : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < C ∧ WaveConstant γ D K ∧
    ∀ {n : ℕ} {c b M S : ℝ} {δ e : ℕ → ℝ} {f : Profile} (h : TrainData n c b),
    let p := reference γ
    let g := fun x => New12.train γ b h.w h.z f (x-3)
    let V := initialSize p (fun y => g (4*y))
    let A := initialSize (soundPair γ p) (fun y => soundPair γ (g (4*y)))
    0 < b → b ≤ η → c ≤ 1 → Near 1 p b f → 0 ≤ S → 0 ≤ M → 2*M ≤ R*b →
    (∀ k, 0 ≤ δ k) → Tendsto δ atTop (𝓝 0) → Tendsto e atTop (𝓝 0) →
    (∀ k, Extendible γ 4 (δ k) M S (J*A) (J*V) D K k g (e k)) →
    ∃ U : Path, Admissible γ 4 8 U ∧ TimeLip 4 8 U ∧ SliceEq 4 (U 0) g ∧
      New12.TrialBounds γ b C f U := by
  obtain ⟨D,hD,hd⟩ := wave_magnitude hg hk
  have H : WaveConstant γ D K := ⟨hD,hd⟩
  obtain ⟨η,C,hη,hle,hC,hs⟩ := New12.train_solution hg hk hj hr
  refine ⟨η,C,D,hη,hle,hC,H,?_⟩
  intro n c b M S δ e f h p g V A hb hb' hc hf hS hM hR hδ hδ' he hext
  choose F hF hinit using fun k => resolved_tracking hg (hδ k) H (hext k).resolve
  let B := fun k : ℕ => (1/2:ℝ)^(k+1)*M
  have hbnd (k) : M + B k ≤ R*b := by
    have hh : B k ≤ M := mul_le_of_le_one_left hM
      (pow_le_one₀ (by norm_num) (by norm_num))
    linarith only [hh,hR]
  have hB : Tendsto B atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
    simpa only [B,pow_succ,zero_mul] using (hpow.mul_const (1/2:ℝ)).mul_const M
  exact hs h hb hb' hc hf hS hδ' hB (fun k => by unfold B; positivity)
    hbnd hF (squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) hinit he)

end Glass.Evolution12

