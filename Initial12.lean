import Stage12
import Next.SlabNear
import Evolution12
import Next.InitialSolver
import Next.TrainSpeed

/-! §4–5. Initial wave fronts on [0,4]. We use the same representative
for the acoustic and full variation budgets. Each positive acoustic fan
is subdivided before attaching any generation-zero labels. -/
noncomputable section
open Set Filter MeasureTheory Metric Real
open scoped Topology
namespace Glass.Initial12
open New12 Evolution12

abbrev Point := ℝ × ℝ × ℝ
def base (γ : ℝ) : Point := (0,0,entropy γ (reference γ))

variable {γ δ D ε B C M A V : ℝ} {K : Set Point} {g : Profile} {e : ℝ} {m : ℕ}

/-- Local radius for the speed law and all intermediate states on a fan. -/
structure Box (γ D ε : ℝ) (K : Set Point) : Prop where
  gas : 1 < γ
  lip : WaveConstant γ D K
  small : 0 < ε
  one : ε ≤ 1
  inside : closedBall (base γ) (D*ε) ⊆ K
  band : ∀ p ∈ closedBall (base γ) (D*ε), ∀ s : ℝ, |s| ≤ ε →
    |acousticC γ p.1 p.2.2 * chi γ s - 1| ≤ 1/4

theorem box (hg : 1 < γ) (hk : IsCompact K) (ho : K ∈ 𝓝 (base γ)) :
    ∃ D ε : ℝ, Box γ D ε K := by
  obtain ⟨D,hD,hl⟩ := wave_magnitude hg hk
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp ho
  obtain ⟨a,F,ha,hF,ht⟩ := train_speed hg
  let b := min r (min a ((1/4)/F))
  have hb : 0 < b := by unfold b; positivity
  let ε := min 1 (min b (b/D))
  have he : 0 < ε := by unfold ε; positivity
  have hd : D*ε ≤ b := (le_div_iff₀' hD).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨D,ε,hg,⟨hD,hl⟩,he,min_le_left _ _,
    (closedBall_subset_closedBall (hd.trans (min_le_left _ _))).trans hs,?_⟩
  intro p hp s hs
  have hu := (mem_closedBall.mp hp).trans hd
  simp only [dist_eq_norm,base,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    Real.norm_eq_abs,sub_zero,max_le_iff] at hu
  refine (ht _ _ s b _ hb ((min_le_right _ _).trans (min_le_left _ _))
    hu.1 hu.2.2 (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (by rw [sub_self,abs_zero]; positivity)).trans ?_
  exact (le_div_iff₀' hF).mp ((min_le_right _ _).trans (min_le_right _ _))

def Motion (f : SliceFront) (s : ℝ) : Prop :=
  |s| ≤ 2 ∧ SignedMotion f s ∧ (family f = 0 → s ≤ -(3/4)) ∧
    (family f = 2 → 3/4 ≤ s)

def fee (i : Fin 3) (σ : ℝ) := if i = 1 then 0 else |σ|

structure Row where
  n : ℕ
  p : ℕ → Point
  i : ℕ → Fin 3
  a : ℕ → ℝ
  d : ℕ → ℝ
  s : ℕ → ℝ

namespace Row
variable (r : Row)
def front (j : ℕ) := SliceFront.wave (r.p j) (r.i j) (r.d j)
def slab : SlabData :=
  ⟨r.n,r.p,fun j => r.front j.val,fun j => r.s j.val,fun j => r.a j.val⟩
def read (y : ℝ) := r.p (((Finset.range r.n).filter fun j => r.a j ≤ y).card)
def mass := ∑ j ∈ Finset.range r.n, |r.d j|
def acoustic := ∑ j ∈ Finset.range r.n, fee (r.i j) (r.d j)
def push (p : Point) (i : Fin 3) (x d s : ℝ) : Row :=
  ⟨r.n+1,fun j => if j ≤ r.n then r.p j else p,
    fun j => if j < r.n then r.i j else i,
    fun j => if j < r.n then r.a j else x,
    fun j => if j < r.n then r.d j else d,
    fun j => if j < r.n then r.s j else s⟩

theorem read_slab (γ y : ℝ) : slabProfile γ r.slab 0 y = rowGas γ (r.read y) := by
  unfold slabProfile slabState read
  change rowGas γ (r.p _) = rowGas γ (r.p _)
  congr 2
  refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i h
    have hi : r.a i.val ≤ y := by
      simpa [slabPos,slab] using (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,hi⟩
  · exact fun _ _ _ _ h => Fin.ext h
  intro j hj
  obtain ⟨hj,hy⟩ := Finset.mem_filter.mp hj
  refine ⟨⟨j,Finset.mem_range.mp hj⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
  simpa [slabPos,slab] using hy

theorem read_last {x : ℝ} (h : ∀ j < r.n, r.a j ≤ x) : r.read x = r.p r.n := by
  have he : (Finset.range r.n).filter (fun j => r.a j ≤ x) = Finset.range r.n :=
    Finset.filter_true_of_mem fun j hj => h j (Finset.mem_range.mp hj)
  rw [read,he,Finset.card_range]

theorem read_push {x d s : ℝ} {p : Point} {i : Fin 3} (y : ℝ) (h : y < x) :
    (r.push p i x d s).read y = r.read y := by
  have he : (Finset.range (r.n+1)).filter
      (fun j => (r.push p i x d s).a j ≤ y) =
      (Finset.range r.n).filter (fun j => r.a j ≤ y) := by
    ext j
    rw [Finset.mem_filter,Finset.mem_filter]
    by_cases hj : j < r.n
    · simp [push,hj,Nat.lt_succ_of_lt hj]
    simp [push,hj,not_le.mpr h]
  have hc : ((Finset.range r.n).filter fun j => r.a j ≤ y).card ≤ r.n :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  unfold read
  change (r.push p i x d s).p (((Finset.range (r.n+1)).filter
    (fun j => (r.push p i x d s).a j ≤ y)).card) = _
  rw [he]
  simp [push,hc]

theorem cost_push (p : Point) (i : Fin 3) (x d s : ℝ) :
    (r.push p i x d s).mass = r.mass + |d| ∧
    (r.push p i x d s).acoustic = r.acoustic + fee i d := by
  simp only [mass,acoustic,push,Finset.sum_range_succ,lt_self_iff_false,ite_false]
  constructor <;> congr 1 <;> refine Finset.sum_congr rfl fun j hj => ?_ <;>
    simp only [Finset.mem_range.mp hj,ite_true]

end Row

/-- Valid partial row. The current endpoint lies within D times the
stock already spent. This bound is propagated when appending a front. -/
structure Good (γ δ D : ℝ) (K : Set Point) (r : Row) : Prop where
  start : r.p 0 = base γ
  stop : ‖r.p r.n - base γ‖ ≤ D*r.mass
  sort : ∀ j < r.n, ∀ k < r.n, j ≤ k → r.a j ≤ r.a k
  loc : ∀ j < r.n, r.a j ∈ Icc (0:ℝ) 4
  row : ∀ j < r.n, (r.front j).OnRow γ δ 2 K (r.p j) (r.p (j+1)) (r.s j)
  motion : ∀ j < r.n, Motion (r.front j) (r.s j)
  real : ∀ j < r.n, r.d j ≠ 0

variable {r : Row} {x d s : ℝ} {i : Fin 3}

theorem Good.push (H : Good γ δ D K r) (hD : WaveConstant γ D K)
    (hx : x ∈ Icc (0:ℝ) 4) (hprev : ∀ j < r.n, r.a j ≤ x)
    (hd : d ≠ 0) (ha : FrontAccuracy γ δ K (r.p r.n) i d s)
    (hm : Motion (.wave (r.p r.n) i d) s) :
    Good γ δ D K (r.push (spaceWave γ i d (r.p r.n)) i x d s) := by
  refine ⟨by simp [Row.push,H.start],?_,?_,?_,?_,?_,?_⟩
  · rw [(r.cost_push _ _ _ _ _).1]
    simp only [Row.push,Nat.not_succ_le_self,ite_false,mul_add]
    rw [← dist_eq_norm]
    refine (dist_triangle _ (r.p r.n) _).trans ?_
    rw [dist_eq_norm,dist_eq_norm]
    exact
      ((add_le_add (hD.2 i _ ha.1 _ ha.2.2.1) H.stop).trans_eq (add_comm _ _))
  · intro j hj k hk hjk
    simp only [Row.push] at *
    split_ifs with hj' hk' hk'
    · exact H.sort _ hj' _ hk' hjk
    · exact hprev j hj'
    · omega
    exact le_rfl
  · intro j hj
    by_cases h : j < r.n
    · simpa [Row.push,h] using H.loc j h
    simpa [Row.push,h] using hx
  · intro j hj
    simp only [Row.push] at hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · simpa [Row.front,Row.push,h,h.le,Nat.succ_le_of_lt h] using H.row j h
    exact (by simpa [Row.front,Row.push,SliceFront.OnRow] using ha)
  · intro j hj
    simp only [Row.push] at hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · simpa [Row.front,Row.push,h,h.le] using H.motion j h
    simpa [Row.front,Row.push] using hm
  intro j hj
  by_cases h : j < r.n
  · simpa [Row.push,h] using H.real j h
  simpa [Row.push,h] using hd


variable {U : ℝ → Point} {p : Point} {w a : ℝ}

def Built (γ δ D : ℝ) (K : Set Point) (x : ℝ) (U : ℝ → Point)
    (p : Point) (w a : ℝ) : Prop :=
  ∃ r : Row, Good γ δ D K r ∧ (∀ j < r.n, r.a j ≤ x) ∧
    r.read = U ∧ r.p r.n = p ∧ r.mass = w ∧ r.acoustic = a

def cut (x : ℝ) (p : Point) (U : ℝ → Point) (y : ℝ) := if x ≤ y then p else U y

theorem cut_cut (x : ℝ) (p q : Point) (U : ℝ → Point) :
    cut x p (cut x q U) = cut x p U := by
  funext y
  by_cases h : x ≤ y <;> simp [cut,h]

theorem Built.tail (h : Built γ δ D K x U p w a) : cut x p U = U := by
  obtain ⟨r,_,h,rfl,rfl,_,_⟩ := h
  funext y
  unfold cut
  split
  · rename_i hy
    exact (r.read_last fun j hj => (h j hj).trans hy).symm
  rfl

theorem Box.single (H : Box γ D ε K) (hδ : 0 < δ) (hw : 0 ≤ w)
    (hp : ‖p-base γ‖ ≤ D*w) (hb : w+|d| ≤ ε)
    (hi : 0 < d → i ≠ 1 → d ≤ δ) :
    ∃ s, FrontAccuracy γ δ K p i d s ∧ Motion (.wave p i d) s := by
  have hd := (le_add_of_nonneg_left hw).trans hb
  have hD := H.lip.1
  have hk : p ∈ closedBall (base γ) (D*ε) := by
    rw [mem_closedBall,dist_eq_norm]
    exact hp.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (abs_nonneg _)).trans hb) hD.le)
  have step (u : ℝ) (hu : |u| ≤ |d|) : spaceWave γ i u p ∈ closedBall (base γ) (D*ε) := by
    rw [mem_closedBall]
    refine (dist_triangle _ p _).trans ?_
    rw [dist_eq_norm,dist_eq_norm]
    refine (add_le_add (H.lip.2 _ _ (H.inside hk) _ (hu.trans (hd.trans H.one))) hp).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hD.le
  let P := spaceWave γ i d p
  have hP : P ∈ closedBall (base γ) (D*ε) := step d le_rfl
  let v := if d ≤ 0 ∨ i = 1 then rowShockSpeed γ i d p else fanSpeed γ i P
  refine ⟨v,⟨H.inside hk,H.inside hP,hd.trans H.one,?_⟩,?_⟩
  · unfold v
    split
    · simpa using hδ.le
    rename_i hn
    push Not at hn
    refine ⟨hi hn.1 hn.2,positive_endpoint_speed H.gas i d p,?_⟩
    intro u hu
    exact H.inside (step u (by rw [abs_of_nonneg hu.1,abs_of_pos hn.1]; exact hu.2))
  have hl := abs_le.mp (H.band p hk (-d) (by rwa [abs_neg]))
  have hr := abs_le.mp (H.band P hP (-d) (by rwa [abs_neg]))
  have hm := abs_le.mp (H.band P hP 0 (by rw [abs_zero]; exact H.small.le))
  rw [chi_zero,mul_one] at hm
  fin_cases i
  · simp [Motion,v,SignedMotion,SliceFront.Moves,family,rowShockSpeed,fanSpeed,abs_le]
    split_ifs <;> constructor <;> constructor <;> linarith
  · simp [Motion,v,SignedMotion,SliceFront.Moves,family,rowShockSpeed]
  · have bounds : 3/4 ≤ v ∧ v ≤ 5/4 := by
      unfold v
      split
      · change 3/4 ≤ acousticC γ P.1 P.2.2 * chi γ (-d) ∧
          acousticC γ P.1 P.2.2 * chi γ (-d) ≤ 5/4
        constructor <;> linarith only [hr]
      simp [fanSpeed]
      constructor <;> linarith only [hm]
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_,fun h => False.elim (by simp [family] at h),
      fun _ => bounds.1⟩
    change 0 ≤ v
    linarith only [bounds]

theorem Built.single (h : Built γ δ D K x U p w a) (H : Box γ D ε K)
    (hδ : 0 < δ) (hx : x ∈ Icc (0:ℝ) 4)
    (hb : w+|d| ≤ ε) (hi : 0 < d → i ≠ 1 → d ≤ δ) :
    let q := spaceWave γ i d p
    Built γ δ D K x (cut x q U) q (w+|d|) (a+fee i d) := by
  intro q
  by_cases hd : d = 0
  · have he : q = p := by simp [q,hd,spaceWave_zero H.gas]
    simpa [he,h.tail,hd,fee] using h
  obtain ⟨r,hg,hp,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨s,hs,hm⟩ := H.single hδ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hg.stop hb hi
  let t := r.push q i x d s
  have ht (j : ℕ) (_ : j < t.n) : t.a j ≤ x := by
    simp only [t,Row.push]
    split
    · exact hp _ ‹_›
    exact le_rfl
  have he : t.p t.n = q := by simp [t,Row.push]
  refine ⟨t,hg.push H.lip hx hp hd hs hm,ht,?_,he,r.cost_push _ _ _ _ _⟩
  funext y
  by_cases hy : x ≤ y
  · rw [cut,ite_eq_left hy,t.read_last (fun j hj => (ht j hj).trans hy),he]
  rw [cut,ite_eq_right hy]
  exact r.read_push y (lt_of_not_ge hy)

/-- Resolve one arbitrary wave into admissible fronts. There is no
uniformity condition on the number of positive steps. -/
theorem Built.wave (h : Built γ δ D K x U p w a) (H : Box γ D ε K)
    (hδ : 0 < δ) (hx : x ∈ Icc (0:ℝ) 4) (i : Fin 3) (hb : w+|d| ≤ ε) :
    let q := spaceWave γ i d p
    Built γ δ D K x (cut x q U) q (w+|d|) (a+fee i d) := by
  by_cases hn : d ≤ 0 ∨ i = 1
  · exact h.single H hδ hx hb (fun h₁ h₂ => False.elim (h₂ (hn.resolve_left h₁.not_ge)))
  push Not at hn
  obtain ⟨n,hN,hd,h₀,h₁,he,_⟩ := fan_division H.gas i p hn.1.le hδ
  let z := d/(n:ℝ)
  let P (k : ℕ) := spaceWave γ i (k*z) p
  have hz : 0 ≤ z := hd.1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hN)
  have hzn : n*z = d := mul_div_cancel₀ d hn'.ne'
  have hstep (k : ℕ) (hk : k ≤ n) :
      Built γ δ D K x (cut x (P k) U) (P k) (w+k*z) (a+k*z) := by
    induction k with
    | zero =>
      have hp : P 0 = p := h₀
      simpa [hp,h.tail] using h
    | succ k ih =>
      have hk' : (↑(k+1 : ℕ) : ℝ)*z ≤ d :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hz).trans_eq hzn
      rw [Nat.cast_succ,add_mul,one_mul] at hk'
      have hbd : w + k*z + |z| ≤ ε := by
        rw [abs_of_nonneg hz]
        rw [abs_of_pos hn.1] at hb
        linarith only [hk',hb]
      have ht := (ih (Nat.le_of_succ_le hk)).single (i := i) H hδ hx hbd (fun _ _ => hd.2)
      have hP : P (k+1) = spaceWave γ i z (P k) := he k hk
      simpa only [hP,Nat.cast_succ,add_mul,one_mul,cut_cut,fee,ite_eq_right hn.2,
        abs_of_nonneg hz,add_assoc] using ht
  have hP : P n = spaceWave γ i d p := h₁
  simpa only [hP,hzn,fee,ite_eq_right hn.2,abs_of_pos hn.1] using hstep n le_rfl


theorem Built.fan (h : Built γ δ D K x U p w a) (H : Box γ D ε K)
    (hδ : 0 < δ) (hx : x ∈ Icc (0:ℝ) 4) (d : Point)
    (hb : w + (|d.1| + |d.2.2| + |d.2.1|) ≤ ε) :
    let q := fanEnd γ p d
    Built γ δ D K x (cut x q U) q (w + (|d.1| + |d.2.2| + |d.2.1|))
      (a + (|d.1| + |d.2.2|)) := by
  have h₁ := h.wave (d := d.1) H hδ hx 0
    (by linarith only [hb,abs_nonneg d.2.2,abs_nonneg d.2.1])
  have h₂ := h₁.wave (d := d.2.1) H hδ hx 1
    (by linarith only [hb,abs_nonneg d.2.2])
  have h₃ := h₂.wave (d := d.2.2) H hδ hx 2 (by linarith only [hb])
  rw [show w + (|d.1| + |d.2.2| + |d.2.1|) = w + |d.1| + |d.2.1| + |d.2.2| by ring]
  simpa [fanEnd,cut_cut,fee,add_assoc] using h₃

def grid (n k : ℕ) : ℝ := 4*k/(n+1:ℝ)

theorem edges (H : Box γ D ε K) (hδ : 0 < δ) {n : ℕ} (P F : ℕ → Point)
    (h₀ : P 0 = base γ) (he : ∀ j < n+2, fanEnd γ (P j) (F j) = P (j+1))
    (hm : (∑ j ∈ Finset.range (n+2), (|(F j).1| + |(F j).2.2| + |(F j).2.1|)) ≤ ε) :
    ∃ r : Row, Good γ δ D K r ∧ r.p r.n = P (n+2) ∧
      r.mass = (∑ j ∈ Finset.range (n+2), (|(F j).1| + |(F j).2.2| + |(F j).2.1|)) ∧
      r.acoustic = (∑ j ∈ Finset.range (n+2), (|(F j).1| + |(F j).2.2|)) ∧
      ∀ y ∈ Ioo (0:ℝ) 1, r.read (4*y) = P (⌊y*((n:ℝ)+1)⌋₊+1) := by
  let m (k : ℕ) := ∑ j ∈ Finset.range k, (|(F j).1| + |(F j).2.2| + |(F j).2.1|)
  let a (k : ℕ) := ∑ j ∈ Finset.range k, (|(F j).1| + |(F j).2.2|)
  let cell (y : ℝ) := ⌊y*((n:ℝ)+1)⌋₊+1
  have hnp : 0 < (n:ℝ)+1 := by positivity
  have aux (k : ℕ) (hk : k ≤ n+2) : ∃ U, Built γ δ D K (grid n k) U (P k) (m k) (a k) ∧
      ∀ y ∈ Ioo (0:ℝ) 1, U (4*y) = P (min k (cell y)) := by
    induction k with
    | zero =>
      let r : Row := ⟨0,fun _ => base γ,fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 0⟩
      have hr : Good γ δ D K r := by
        constructor <;> simp [r,Row.mass]
      exact ⟨r.read,⟨r,hr,by simp [r],rfl,h₀.symm,by simp [m,Row.mass,r],
        by simp [a,Row.acoustic,r]⟩,fun y _ => by simp [Row.read,r,h₀]⟩
    | succ k ih =>
      obtain ⟨U,hB,hU⟩ := ih (Nat.le_of_succ_le hk)
      have hk' : k ≤ n+1 := Nat.le_of_succ_le_succ hk
      have hx : grid n k ∈ Icc (0:ℝ) 4 := by
        unfold grid
        refine ⟨by positivity,(div_le_iff₀ hnp).mpr ?_⟩
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk') (by norm_num)
      have hm' : m (k+1) ≤ ε :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          (fun j _ _ => by positivity)).trans hm
      unfold m at hm'
      rw [Finset.sum_range_succ] at hm'
      have h₁ := hB.fan H hδ hx (F k) hm'
      dsimp only at h₁
      rw [he k hk] at h₁
      let W := cut (grid n k) (P (k+1)) U
      refine ⟨W,?_,?_⟩
      · obtain ⟨r,hr,hx,hU',hp,hm'',ha⟩ := h₁
        have hle : grid n k ≤ grid n (k+1) := by
          unfold grid
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (Nat.le_succ k)) (by norm_num)) hnp.le
        refine ⟨r,hr,fun j hj => (hx j hj).trans hle,hU',hp,?_,?_⟩
        · simpa only [m,Finset.sum_range_succ] using hm''
        simpa only [a,Finset.sum_range_succ] using ha
      intro y hy
      have hle : grid n k ≤ 4*y ↔ k < cell y := by
        rw [grid,div_le_iff₀ hnp,mul_assoc,mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 4)]
        unfold cell
        rw [Nat.lt_succ_iff,Nat.le_floor_iff (mul_pos hy.1 hnp).le]
      unfold W cut
      split
      · rename_i h
        rw [min_eq_left (hle.mp h)]
      rename_i h
      have h₃ : cell y ≤ k := le_of_not_gt (mt hle.mpr h)
      rw [hU y hy,min_eq_right h₃,min_eq_right (h₃.trans (Nat.le_succ k))]
  obtain ⟨U,⟨r,hr,_,hrU,hp,hM,ha⟩,hU⟩ := aux (n+2) le_rfl
  refine ⟨r,hr,hp,hM,ha,?_⟩
  intro y hy
  have hlt : y*((n:ℝ)+1) < n+1 := by nlinarith only [hy.2,hnp]
  have hcell : cell y ≤ n+2 := by
    have hh : ⌊y*((n:ℝ)+1)⌋₊ < n+1 :=
      (Nat.floor_lt (mul_pos hy.1 hnp).le).mpr (by simpa using hlt)
    unfold cell
    omega
  rw [hrU,hU y hy,min_eq_right hcell]


namespace Row
variable (r : Row)

def trace : Trace (Fin r.n) 0 where
  s := fun _ => ⟨0,0,0,0,0,0,le_rfl,Or.inl (by decide),le_rfl,fun _ => rfl⟩
  birth := fun _ => 0
  death := fun _ => 1
  start := Fin.val
  family := fun j => family (r.front j.val)
  left := fun _ h => False.elim (Nat.not_lt_zero _ h)
  right := fun _ h => False.elim (Nat.not_lt_zero _ h)
  valid := fun _ h => False.elim (Nat.not_lt_zero _ h)

def weight (j : Fin r.n) := |r.d j.val|

theorem stock : r.trace.order.stock r.weight 0 = r.mass := by
  simp only [MeetingOrder.stock,Trace.order,trace,le_refl,Finset.filter_true,weight,mass]
  exact Fin.sum_univ_eq_sum_range (fun j => |r.d j|) _

theorem moving : r.trace.order.moving r.weight 0 = r.acoustic := by
  rw [MeetingOrder.moving,Finset.sum_filter,acoustic,
    ← Fin.sum_univ_eq_sum_range (fun j => fee (r.i j) (r.d j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Trace.order,trace,le_refl,true_and,front,family,weight,fee]
  generalize r.i j.val = i
  fin_cases i <;> simp

theorem occ (j : Fin r.n) :
    occupants r.trace.s r.trace.birth r.trace.death r.trace.start 0 j.val = {j} := by
  ext i
  simp [occupants,trace,site,Fin.ext_iff]

def history (T : ℝ) : FrontHistory := ⟨0,fun k => if k = 0 then 0 else T,fun _ => r.slab⟩

def span := {t ∈ Icc (0:ℝ) 8 | Monotone (slabPos r.slab t)}

theorem mono_zero (h : Good γ δ D K r) : Monotone (slabPos r.slab 0) := by
  intro i j hij
  simpa [slabPos,slab] using h.sort i.val i.isLt j.val j.isLt hij

theorem first (h : Good γ δ D K r) : ∃ T, IsGreatest r.span T := by
  have hc : Continuous (slabPos r.slab) := by
    unfold slabPos
    fun_prop
  exact (isCompact_Icc.inter_right (isClosed_monotone.preimage hc)).exists_isGreatest
    ⟨0,⟨le_rfl,by norm_num⟩,r.mono_zero h⟩

def run (h : Good γ δ D K r) (he : r.p r.n = base γ) (hc : 0 ≤ C)
    (hb : 8*C*r.mass ≤ 1) {T : ℝ} (ht : T ∈ r.span) (m : ℕ) :
    Run (r.history T) (Fin r.n) γ 4 δ C 2 K m where
  tr := r.trace
  w := r.weight
  gen := fun _ => 0
  tag := fun j => shock (r.front j.val)
  nonneg := fun _ => abs_nonneg _
  coeff := hc
  small := by
    change 8*C*r.trace.order.stock r.weight 0 ≤ 1
    rwa [r.stock]
  born := fun _ => le_rfl
  zero := fun _ _ => rfl
  cutoff := by
    intro j hj
    change (r.i j.val).castSucc = 3 at hj
    generalize r.i j.val = i at hj
    fin_cases i <;> simp at hj
  growth := fun _ h => False.elim (Nat.not_lt_zero _ h)
  cost := fun _ h => False.elim (Nat.not_lt_zero _ h)
  valid := by
    intro k hk j _ _
    change k ≤ 0 at hk
    rw [Nat.eq_zero_of_le_zero hk]
    exact j.isLt
  aligned := by
    intro k hk
    change k ≤ 0 at hk
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    intro j i _ _ hij
    change i.val = j.val at hij
    exact ⟨congrArg (fun n => family (r.front n)) hij,
      congrArg (fun n => shock (r.front n)) hij⟩
  exactSize := by
    intro k hk
    change k ≤ 0 at hk
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    intro j
    change Fin r.n at j
    change size (r.front j.val) = ∑ i ∈ occupants r.trace.s r.trace.birth r.trace.death r.trace.start 0 j.val, r.weight i
    rw [r.occ j,Finset.sum_singleton]
    exact add_zero _
  time := by
    intro i _ j _ hij
    simp only [history]
    split_ifs <;> first | exact le_rfl | exact ht.1.1 | omega
  start := rfl
  stop := ht.1.2
  faces := by
    intro k hk
    change k ≤ 0 at hk
    rw [Nat.eq_zero_of_le_zero hk]
    exact ⟨r.mono_zero h,ht.2⟩
  matchRow := fun _ h => False.elim (Nat.not_lt_zero _ h)
  matchPos := fun _ h => False.elim (Nat.not_lt_zero _ h)
  window := by
    intro j _ _
    simpa [FrontHistory.position,history,slab,trace,slabPos] using h.loc j.val j.isLt
  accuracy := fun _ _ j => h.row _ j.isLt
  tails := fun _ _ => ⟨h.start,he.trans h.start.symm⟩
  speed := fun _ _ j => h.motion _ j.isLt

end Row

def mesh (m : ℕ) : ℝ := 1/((m:ℝ)+1)

namespace Row
variable {r : Row}

/-- Separate initially coincident fronts, without changing their strength,
state sequence, speed law, endpoint states or labels. -/
def spread (r : Row) (k : ℕ) : Row :=
  {r with a := fun j => (1-mesh k)*r.a j+mesh k*grid r.n j}

theorem portion (k : ℕ) : 0 < mesh k ∧ mesh k ≤ 1 := by
  unfold mesh
  exact ⟨by positivity,by rw [div_le_iff₀ (by positivity)]; simp⟩

theorem strict (h : Good γ δ D K r) (k : ℕ) :
    StrictMono (slabPos (r.spread k).slab 0) := by
  intro i j hij
  have hl : i.val < j.val := hij
  have hm := h.sort i.val i.isLt j.val j.isLt hl.le
  have hs : grid r.n i.val < grid r.n j.val := by
    unfold grid
    gcongr
  simp only [slabPos,slab,spread,mul_zero,add_zero]
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (portion k).2))
    (mul_lt_mul_of_pos_left hs (portion k).1)

theorem valid (h : Good γ δ D K r) (k : ℕ) : Good γ δ D K (r.spread k) := by
  refine ⟨h.start,h.stop,?_,?_,h.row,h.motion,h.real⟩
  · intro i hi j hj hij
    have := (strict h k).monotone (a := ⟨i,hi⟩) (b := ⟨j,hj⟩) hij
    simpa [slabPos,slab] using this
  intro i hi
  change i < r.n at hi
  have hg : grid r.n i ≤ 4 := by
    unfold grid
    rw [div_le_iff₀ (by positivity)]
    gcongr
    exact (Nat.cast_le.mpr hi.le).trans (le_add_of_nonneg_right zero_le_one)
  have h₁ := mul_le_mul_of_nonneg_left (h.loc i hi).2 (sub_nonneg.mpr (portion k).2)
  have h₂ := mul_le_mul_of_nonneg_left hg (portion k).1.le
  change (1-mesh k)*r.a i + mesh k * grid r.n i ∈ Icc (0:ℝ) 4
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr (portion k).2) (h.loc i hi).1)
    (mul_nonneg (portion k).1.le (by unfold grid; positivity)),by linarith only [h₁,h₂]⟩

theorem positive_duration {z : SlabData} (h : StrictMono (slabPos z 0)) :
    ∃ t ∈ Ioc (0:ℝ) 8, StrictMono (slabPos z t) := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j : Fin z.m, i < j → slabPos z t i < slabPos z t j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · have hc (l : Fin z.m) : Continuous (fun t => slabPos z t l) := by unfold slabPos; fun_prop
      exact (((hc i).continuousWithinAt (s := Ioi (0:ℝ))).tendsto.eventually_lt
        (hc j).continuousWithinAt.tendsto (h hij)).mono fun _ ht _ => ht
    exact Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨t,ht,hh⟩ := (he.and (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 8))).exists
  exact ⟨t,hh,fun _ _ h => ht _ _ h⟩

theorem close (h : Good γ δ D K r) :
    Tendsto (fun k => l1 4 (slabProfile γ (r.spread k).slab 0) (slabProfile γ r.slab 0))
      atTop (𝓝 0) := by
  let u := fun k => slabProfile γ (r.spread k).slab 0
  let v := slabProfile γ r.slab 0
  let L := ∑ j ∈ Finset.range (r.n+1), ‖rowGas γ (r.p j)‖
  have hi (k) : Integrable (u k) (dx 4) := (slab_near (strict h k).monotone).1
  have hj : Integrable v (dx 4) := (slab_near (r.mono_zero h)).1
  have hn (j : ℕ) (hj : j ≤ r.n) : ‖rowGas γ (r.p j)‖ ≤ L :=
    Finset.single_le_sum (f := fun j => ‖rowGas γ (r.p j)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have hb (k : ℕ) : ∀ᵐ x ∂dx 4, ‖‖u k x-v x‖‖ ≤ L+L := by
    refine Eventually.of_forall fun x => ?_
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add
      (hn _ (Replace.bound (r.spread k).slab 0 x)) (hn _ (Replace.bound r.slab 0 x)))
  have hx (i : Fin r.n) : Tendsto (fun k => (r.spread k).a i.val) atTop (𝓝 (r.a i.val)) := by
    have hm : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [spread] using (((tendsto_const_nhds (x := (1:ℝ))).sub hm).mul_const
      (r.a i.val)).add (hm.mul_const (grid r.n i.val))
  have ht : ∀ᵐ x ∂dx 4, Tendsto (fun k => ‖u k x-v x‖) atTop (𝓝 0) := by
    have hne : ∀ᵐ x ∂dx 4, ∀ i : Fin r.n, x ≠ r.a i.val :=
      ae_all_iff.mpr fun i => ae_restrict_of_ae (volume.ae_ne _)
    filter_upwards [hne] with x h
    have hall : ∀ᶠ k in atTop, ∀ i : Fin r.n, (r.spread k).a i.val ≤ x ↔ r.a i.val ≤ x := by
      refine eventually_all.mpr fun i => ?_
      rcases (h i).lt_or_gt with h|h
      · exact ((hx i).eventually (lt_mem_nhds h)).mono fun _ h' => iff_of_false
          (not_le.mpr h') (not_le.mpr h)
      exact ((hx i).eventually (gt_mem_nhds h)).mono fun _ h' => iff_of_true h'.le h.le
    apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    filter_upwards [hall] with k hk
    have he : u k x = v x := by
      unfold u v slabProfile slabState
      simp only [slabPos,slab,spread,mul_zero,add_zero]
      congr 3
      exact Finset.filter_congr fun i _ => hk i
    simp [he]
  have : IsFiniteMeasure (dx 4) := by unfold dx; infer_instance
  simpa only [integral_zero,Pi.sub_apply,l1,u,v] using
    tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ)) (fun _ => L+L)
      (fun k => ((hi k).sub hj).norm.aestronglyMeasurable) (integrable_const _) hb ht

end Row

theorem Good.separate (h : Good γ δ D K r)
    (hi : Integrable g (dx 4)) (he : l1 4 (slabProfile γ r.slab 0) g ≤ e)
    (m : ℕ) :
    ∃ q : Row, Good γ δ D K q ∧ StrictMono (slabPos q.slab 0) ∧
      q.p q.n = r.p r.n ∧ q.mass = r.mass ∧ q.acoustic = r.acoustic ∧
      l1 4 (slabProfile γ q.slab 0) g ≤ e + mesh m := by
  obtain ⟨k,hk⟩ := ((Row.close h).eventually (gt_mem_nhds (Row.portion m).1)).exists
  refine ⟨r.spread k,Row.valid h k,Row.strict h k,rfl,rfl,rfl,?_⟩
  have h₁ := (slab_near (γ := γ) (L := 4) (Row.strict h k).monotone).1
  have h₂ := (slab_near (γ := γ) (L := 4) (r.mono_zero h)).1
  exact (l1_tri h₁ h₂ hi).trans ((add_le_add hk.le he).trans_eq (add_comm _ _))

/-- The first flight is maximal up to the observation horizon. No
constraint on the front order after the first collision enters here. -/
def First (u : Trial γ 4 δ M 2 A V D K m g e) :=
  u.G.N = 0 ∧ IsGreatest {t ∈ Icc (0:ℝ) 8 | Monotone (slabPos (u.G.b 0) t)}
    (u.G.t 1) ∧ 0 < u.G.t 1 ∧ StrictMono (slabPos (u.G.b 0) 0) ∧ ∀ j, 0 < size ((u.G.b 0).f j)

theorem Good.trial (h : Good γ δ D K r) (hstrict : StrictMono (slabPos r.slab 0)) (he : r.p r.n = base γ) (hc : 0 ≤ C)
    (hb : 8*C*r.mass ≤ 1) (hM : 2*r.mass ≤ M) (hA : 4*r.acoustic ≤ A)
    (hV : (D+1+C)*(2*r.mass) ≤ V) (ha : l1 4 (slabProfile γ r.slab 0) g ≤ e) :
    ∃ u : Trial γ 4 δ M 2 A V D K m g e, First u ∧ u.C = C := by
  obtain ⟨T,ht⟩ := r.first h
  obtain ⟨t,hat,hsort⟩ := Row.positive_duration hstrict
  have hpos : 0 < T := hat.1.trans_le (ht.2 ⟨⟨hat.1.le,hat.2⟩,hsort.monotone⟩)
  let R := r.run h he hc hb ht.1 m
  have hI : R.Initial D A V M := by
    change 2*r.trace.order.stock r.weight 0 ≤ M ∧ 4*r.trace.order.moving r.weight 0 ≤ A ∧
      (D+1+C)*(2*r.trace.order.stock r.weight 0) ≤ V
    rw [r.stock,r.moving]
    exact ⟨hM,hA,hV⟩
  refine ⟨⟨r.history T,Fin r.n,C,R,hI,ha⟩,⟨rfl,ht,hpos,hstrict,?_⟩,rfl⟩
  intro j
  change 0 < |r.d j.val| + 0
  simpa using abs_pos.mpr (h.real j.val j.isLt)


def unit (g : Profile) : Profile := fun x => g (4*x)
def full (γ : ℝ) (g : Profile) := initialSize (reference γ) (unit g)
def moving (γ : ℝ) (g : Profile) :=
  initialSize (soundPair γ (reference γ)) (soundPair γ ∘ unit g)

theorem l1_four {f g h : Profile} (he : ∀ y ∈ Ioo (0:ℝ) 1, f (4*y) = h y) :
    l1 4 f g = 4*l1 1 h (unit g) := by
  have hw : l1 1 (unit f) (unit g) = (4:ℝ)⁻¹ * l1 4 f g := by
    have hc (x : ℝ) : x/(4:ℝ)⁻¹ = 4*x := by rw [div_inv_eq_mul,mul_comm]
    change l1 1 (fun x => f (4*x)) (fun x => g (4*x)) = _
    simpa only [inv_mul_cancel₀ (by norm_num : (4:ℝ) ≠ 0),hc] using
      scale_l1 (L := 4) (a := (4:ℝ)⁻¹) (by norm_num) f g
  have hh : l1 1 (unit f) (unit g) = l1 1 h (unit g) := by
    unfold l1
    apply integral_congr_ae
    unfold dx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    simp only [unit,he y hy]
  linarith only [hw,hh]

/-- Every small datum, not necessarily a finite train, has a sequence of
first flights. The error is fixed before choosing the front mesh δ.
The two mass bounds remain separate even for pure entropy data. -/
theorem prepare (H : Box γ D ε K) (hC : 0 ≤ C) :
    ∃ η B J : ℝ, 0 < η ∧ 0 < B ∧ 1 ≤ J ∧
    ∀ g : Profile, Near 4 (reference γ) η g →
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ m : ℕ, ∀ δ : ℝ, 0 < δ →
        ∃ u : Trial γ 4 δ (2*B*full γ g) 2 (J*moving γ g) (J*full γ g) D K m g (e m),
          First u ∧ u.C = C := by
  have hg := H.gas
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨z,B,L,_,hz,hB,hL,_,hsolver⟩ := initial_solver hg hp
  let η := min z (min (ε/B) (1/(8*(C+1)*B)))
  have hε := H.small
  have hη : 0 < η := by unfold η; positivity
  let J := max 1 (max (4*L) ((D+1+C)*(2*B)))
  refine ⟨η,B,J,hη,hB,le_max_left _ _,?_⟩
  intro g hg'
  have hw : Near 1 (reference γ) η (unit g) :=
    window_near (U := fun _ => g) (by norm_num : (0:ℝ) < 4) hg'
  have hV : full γ g ≤ η := (exact_initial_size hη.le hw).2.1
  have hZ : Near 1 (reference γ) z (unit g) :=
    ⟨hw.1,hw.2.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
  obtain ⟨_,_,f,_,ht,h⟩ := hsolver _ hZ
  refine ⟨fun n => 4*l1 1 (stepTail f (reference γ) n) (unit g) + mesh n,
    by simpa only [mul_zero,zero_add] using (ht.const_mul 4).add (show Tendsto mesh atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat),?_⟩
  intro n δ hd
  obtain ⟨_,_,hx,_,_,_,_,_,_,Q,hQ,hA,hM⟩ := h n
  let q := sampleRow (fun x => log (pressure γ (f x))) (log (pressure γ (reference γ))) n
  let v := sampleRow (fun x => f x 1) (reference γ 1) n
  let s := sampleRow (fun x => entropy γ (f x)) (entropy γ (reference γ)) n
  let P (j : ℕ) : Point := (q j,v j,s j)
  let F (j : ℕ) : Point := (q j-Q j,starJump γ (q j) (s j) (q (j+1)) (s (j+1)) (Q j),
    q (j+1)-Q j)
  have he (j : ℕ) (hj : j < n+2) : fanEnd γ (P j) (F j) = P (j+1) :=
    (hQ j hj).2.1
  have href : pressure γ (reference γ) = 1 :=
    pressure_conserved hg (w := triple γ 0 1) (one_pos.trans hg)
  have hv : reference γ 1 = 0 := rfl
  have h₀ : P 0 = base γ := by simp [P,q,v,s,sampleRow,href,hv,base]
  have h₁ : P (n+2) = base γ := by simp [P,q,v,s,sampleRow,href,hv,base]
  have hmass : (∑ j ∈ Finset.range (n+2), (|(F j).1| + |(F j).2.2| + |(F j).2.1|)) ≤
      B*full γ g := by
    simp only [F,show ∀ i j, |q i-Q j| = |Q j-q i| from fun _ _ => abs_sub_comm _ _]
    exact hM
  have hac : (∑ j ∈ Finset.range (n+2), (|(F j).1| + |(F j).2.2|)) ≤
      L*moving γ g := by
    simp only [F,show ∀ i j, |q i-Q j| = |Q j-q i| from fun _ _ => abs_sub_comm _ _]
    exact hA
  have hb := (le_min_iff.mp (le_min_iff.mp hV).2)
  obtain ⟨r,hr,hp',hm,ha,hy⟩ := edges H hd P F h₀ he (hmass.trans ((le_div_iff₀' hB).mp hb.1))
  have hs : r.mass ≤ B*full γ g := hm.trans_le hmass
  have hsmall : 8*C*r.mass ≤ 1 := by
    have h₁ := (le_div_iff₀' (by positivity : 0 < 8*(C+1)*B)).mp hb.2
    have hz : 0 ≤ full γ g := ENNReal.toReal_nonneg
    linarith only [mul_le_mul_of_nonneg_left hs hC,h₁,mul_nonneg hB.le hz]
  have herr : l1 4 (slabProfile γ r.slab 0) g ≤ 4*l1 1 (stepTail f (reference γ) n) (unit g) := by
    refine le_of_eq (l1_four ?_)
    intro y hyy
    rw [r.read_slab,hy y hyy,hx y hyy]
    rfl


  obtain ⟨q',hq',hstrict,heq,hsize,hsize',he'⟩ := hr.separate hg'.1 herr n
  refine hq'.trial hstrict (heq.trans (hp'.trans h₁)) hC (by rw [hsize]; exact hsmall)
    (by rw [hsize]; linarith only [hs]) ?_ ?_ he'
  · have hj : 4*L ≤ J := (le_max_left _ _).trans (le_max_right _ _)
    rw [hsize']
    linarith only [ha,hac,mul_le_mul_of_nonneg_right hj
      (show 0 ≤ moving γ g from ENNReal.toReal_nonneg)]
  · have hj : (D+1+C)*(2*B) ≤ J := (le_max_right _ _).trans (le_max_right _ _)
    rw [hsize]
    have hD := H.lip.1
    linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ D+1+C),
      mul_le_mul_of_nonneg_right hj (show 0 ≤ full γ g from ENNReal.toReal_nonneg)]
attribute [local instance] Trial.fi Trial.de

/-- What is left after initialization. Only positive event counts
need a cutoff certificate. The invariant may depend on the specific
initialization, which includes the chosen subdivision of every fan. -/
def Continue (u : Trial γ 4 δ M 2 A V D K m g e) : Prop :=
  let P := Trial γ 4 δ M 2 A V D K m g e
  ∃ (I J d : ℕ) (ok : P → Prop), ok u ∧
    (∀ v : P, ok v → 0 < v.G.N → v.r.tr.Cutoff I J d) ∧
    ∀ v : P, ok v → v.G.t (v.G.N+1) < 8 → ∃ w : P, ok w ∧ w.G.N = v.G.N+1

theorem First.extendible {u : Trial γ 4 δ M 2 A V D K m g e} (h : First u)
    (hc : Continue u) : Extendible γ 4 δ M 2 A V D K m g e := by
  obtain ⟨I,J,d,ok,ho,hc,hs⟩ := hc
  refine ⟨I,J,d,ok,⟨u,ho,h.1⟩,?_,hs⟩
  intro v hv
  rcases Nat.eq_zero_or_pos v.G.N with hn|hn
  · refine ⟨∅,fun _ => 0,by simp,by simp,?_,?_⟩ <;> intro k hk <;> omega
  exact hc v hv hn



/-- The actual translated Euler train supplies all initial data,
budgets and vanishing errors. The remaining hypothesis is an event
continuation rule for the chosen prefixes. -/
theorem train_initial (hg : 1 < γ) (hk : IsCompact K) (ho : K ∈ 𝓝 (base γ))
    (hC : 0 ≤ C) :
    ∃ η Z D B J : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < Z ∧ WaveConstant γ D K ∧
      0 < B ∧ 1 ≤ J ∧
    ∀ {n : ℕ} {c b : ℝ} {f : Profile} (h : TrainData n c b),
    let g := fun x => New12.train γ b h.w h.z f (x-3)
    0 < b → b ≤ η → c ≤ 1 → Near 1 (reference γ) b f →
    ∃ (e : ℕ → ℝ) (u : ∀ m, Trial γ 4 (mesh m) (2*B*full γ g) 2 (J*moving γ g)
        (J*full γ g) D K m g (e m)),
      Tendsto e atTop (𝓝 0) ∧ (∀ m, First (u m) ∧ (u m).C = C) ∧
      ((∀ m, Continue (u m)) →
      ∃ U : Path, Admissible γ 4 8 U ∧ TimeLip 4 8 U ∧ SliceEq 4 (U 0) g ∧
        New12.TrialBounds γ b Z f U) := by
  obtain ⟨D,ε,H⟩ := box hg hk ho
  obtain ⟨a,B,J,ha,hB,hJ,hprep⟩ := prepare H hC
  obtain ⟨ρ,R,hρ,hρ',hR,hs⟩ := New12.train_scales hg ha
  have hR' : 0 < 4*B*R := by positivity
  obtain ⟨η,Z,hη,_,hZ,hsol⟩ := New12.train_solution hg hk hJ hR'
  refine ⟨min ρ η,Z,D,B,J,lt_min hρ hη,(min_le_left _ _).trans hρ',hZ,H.lip,hB,hJ,?_⟩
  intro n c b f h g hb hb' hc hf
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb'
  obtain ⟨hg',hV,_⟩ := hs h hb hb₁ hc hf
  obtain ⟨e,he,hinit⟩ := hprep g hg'
  have hd (m) : 0 < mesh m := by unfold mesh; positivity
  choose u hu using fun m => hinit m _ (hd m)
  refine ⟨e,u,he,hu,?_⟩
  intro hnext
  let M := 2*B*full γ g
  let aux := fun k : ℕ => (1/2:ℝ)^(k+1)*M
  have hM : 0 ≤ M := mul_nonneg (by positivity) hV.1
  have hM' : M ≤ 2*B*(R*b) := mul_le_mul_of_nonneg_left hV.2 (by positivity)
  choose F hF herr using fun k => resolved_tracking hg (hd k).le H.lip
    ((hu k).1.extendible (hnext k)).resolve
  have hbnd (k) : M + aux k ≤ 4*B*R*b := by
    have hl : aux k ≤ M := mul_le_of_le_one_left hM
      (pow_le_one₀ (by norm_num) (by norm_num))
    linarith only [hl,hM']
  have hb₀ : Tendsto aux atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
    simpa only [aux,pow_succ,zero_mul] using (hpow.mul_const (1/2:ℝ)).mul_const M
  exact hsol (δ := mesh) (M := M) h hb hb₂ hc hf (by norm_num : (0:ℝ) ≤ 2)
    tendsto_one_div_add_atTop_nhds_zero_nat hb₀ (fun k => by unfold aux; positivity)
    hbnd hF (squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) herr he)

end Glass.Initial12

