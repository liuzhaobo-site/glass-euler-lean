import Window12
import Paper.Sections.LaunchTableRows

/-! §8.1–2. At the current interaction point use every eligible grid centre,
on either side, for the common ordinary-wave and compensator distribution.
The smaller left-hand interval is used only to count centres. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ} {p : State}


section Geometry

def pool (H : ℝ) (N : ℕ) (t x : ℝ) : Finset (Fin (24*N)) :=
  Finset.univ.filter fun i =>
    launchCenter N i + |t - H/2|/2 + 3*meshWidth 0 N ≤ H/8 ∧
    |x - launchCenter N i| ≤ √(meshWidth 0 N)

structure InGate (H s x : ℝ) : Prop where
  mesh : x ∈ Icc (-1/8:ℝ) (9/8)
  gate : x + |s-H/2|/2 ≤ H/8

theorem pool_size {P : ℕ} (hw : 0 < meshWidth 0 N)
    (hf : meshWidth 0 N ≤ launchResolution P)
    (hs : s ∈ Ico t (t + meshWidth 0 N)) (hx : InGate H s x) :
    1/(2*√(meshWidth 0 N)) ≤ ((pool H N t x).card : ℝ) := by
  let w := meshWidth 0 N
  let m := ⌈1/(2*√w)⌉₊
  have hw' : 0 < w := hw
  have hN : 0 < N := by
    by_contra! hh
    have he : N = 0 := by omega
    subst N
    norm_num [meshWidth] at hw
  obtain ⟨z,hz⟩ := launchCenter_cover hN
    (show x ∈ Icc (-1:ℝ) 2 from ⟨by linarith [hx.mesh.1],by linarith [hx.mesh.2]⟩)
  have hr := (le_div_iff₀ (by positivity)).mp
    (sqrt_le_iff.mpr ⟨by positivity,hf⟩)
  have hr' : √w ≤ 1/20 := by
    change √w * (20*((P:ℝ)+1)) ≤ 1 at hr
    linarith [show 0 ≤ √w * (P:ℝ) by positivity]
  have hsq : 20*w ≤ √w := by
    have h := mul_le_mul_of_nonneg_right hr' (sqrt_nonneg w)
    rw [Real.mul_self_sqrt hw'.le] at h
    linarith
  have hj (j : Fin m) : (j.val:ℝ)*w ≤ √w/2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*√w)).mp (Nat.lt_ceil.mp j.isLt)
    have hu := mul_le_mul_of_nonneg_right h.le (sqrt_nonneg w)
    rw [mul_assoc,mul_assoc,Real.mul_self_sqrt hw'.le] at hu
    linarith
  have hsub (j : Fin m) : 4+j.val ≤ z.val := by
    have hz' : x - (-1 + (z.val:ℝ)*w + w/2) ≤ w/2 := (abs_le.mp hz).2
    have hh : (4+(j.val:ℝ))*w ≤ (z.val:ℝ)*w := by
      linarith [hx.mesh.1,hj j]
    exact_mod_cast le_of_mul_le_mul_right hh hw'
  let g : Fin m → Fin (24*N) := fun j => ⟨z.val - (4+j.val),by omega⟩
  have hg (j : Fin m) :
      launchCenter N (g j) = launchCenter N z - (4+(j.val:ℝ))*w := by
    simp only [launchCenter,g,w,Nat.cast_sub (hsub j)]
    push_cast
    ring
  have hm (j : Fin m) : g j ∈ pool H N t x := by
    rw [pool,Finset.mem_filter]
    refine ⟨Finset.mem_univ _,?_⟩
    have hh : -(w/2) ≤ x - launchCenter N z ∧ x - launchCenter N z ≤ w/2 := abs_le.mp hz
    have h₁ : 7*w/2 ≤ x - launchCenter N (g j) := by
      rw [hg]
      linarith [show 0 ≤ (j.val:ℝ)*w by positivity]
    have h₂ : x - launchCenter N (g j) ≤ √w := by
      rw [hg]
      linarith [hj j]
    have ht : |t-H/2| ≤ w + |s-H/2| := by
      apply (abs_sub_le t s (H/2)).trans
      rw [abs_of_nonpos (sub_nonpos.mpr hs.1)]
      linarith [show s < t+w from hs.2]
    change launchCenter N (g j) + |t - H/2|/2 + 3*w ≤ H/8 ∧ |x-launchCenter N (g j)| ≤ √w
    exact ⟨by linarith [hx.gate],abs_le.mpr ⟨by linarith,h₂⟩⟩
  have hc : m ≤ (pool H N t x).card := by
    have hh : (Finset.univ : Finset (Fin m)).card ≤ (pool H N t x).card := by
      apply Finset.card_le_card_of_injOn g
      · exact fun i _ => hm i
      · intro i _ j _ h
        have he : z.val - (4+i.val) = z.val - (4+j.val) := congrArg Fin.val h
        have := hsub i
        have := hsub j
        omega
    simpa using hh
  exact (Nat.le_ceil _).trans (by exact_mod_cast hc)

def poolIndex (H : ℝ) (N : ℕ) (t x : ℝ) :
    Fin (pool H N t x).card ↪ Fin (24*N) :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe (pool H N t x))).symm.toEmbedding).trans
    ⟨Subtype.val,Subtype.val_injective⟩

theorem poolIndex_mem (i : Fin (pool H N t x).card) :
    poolIndex H N t x i ∈ pool H N t x :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe (pool H N t x))).symm i).property

theorem poolIndex_onto {i : Fin (24*N)} (hi : i ∈ pool H N t x) :
    ∃ j, poolIndex H N t x j = i := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe (pool H N t x))
  exact ⟨e ⟨i,hi⟩,congrArg Subtype.val (e.symm_apply_apply ⟨i,hi⟩)⟩

end Geometry

section Law

def poolCenter (H : ℝ) (N : ℕ) (t x : ℝ) (j : Fin (pool H N t x).card) : ℝ :=
  launchCenter N (poolIndex H N t x j)

theorem poolCenter_spec (j : Fin (pool H N t x).card) :
    poolCenter H N t x j + |t-H/2|/2 + 3*meshWidth 0 N ≤ H/8 ∧
    |x - poolCenter H N t x j| ≤ √(meshWidth 0 N) :=
  (Finset.mem_filter.mp (poolIndex_mem j)).2

/-- The denominator and cap hold uniformly over the input principal positions.
Only the input positions vary in the continuity assertion. -/
theorem pool_law {P : ℕ} (hc : IsCutProfile H₀) (hw : 0 < meshWidth 0 N)
    (hf : meshWidth 0 N ≤ launchResolution P)
    (hs : s ∈ Ico t (t + meshWidth 0 N)) (hx : InGate H s x) :
    let w := meshWidth 0 N
    let X := poolCenter H N t x
    let f := fun Y : Fin P → ℝ => launchWeight H₀ w X Y
    Continuous f ∧ ∀ Y, 1/(4*√w) ≤ (∑ i, launchRaw H₀ w (X i) Y) ∧
      FullSplit (f Y) ∧ (∀ i, f Y i ≤ 4*√w) ∧
      (∀ i, 0 < f Y i → ∀ j, w < |X i - Y j|) := by
  let m := (pool H N t x).card
  have hsize := pool_size hw hf hs hx
  have hn : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hsize
  have hp : 10 * P ≤ m := by
    have h := sqrt_le_iff.mpr ⟨by positivity,hf⟩
    have hh := (le_div_iff₀ (by positivity)).mp h
    have hp' : 10 * (P:ℝ) ≤ 1 / (2*√(meshWidth 0 N)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [sqrt_nonneg (meshWidth 0 N)])
    exact_mod_cast hp'.trans hsize
  have hdist (i j : Fin m) (hne : i ≠ j) : meshWidth 0 N ≤
      |poolCenter H N t x i - poolCenter H N t x j| :=
    launchCenter_sep hw ((poolIndex H N t x).injective.ne hne)
  refine ⟨launchWeight_continuous hc hw hdist (by exact_mod_cast hn) hp,?_⟩
  intro Y
  obtain ⟨ha,hb,hfar⟩ := launchWeight_bounds hc hw hdist (by exact_mod_cast hn) hp Y
  have hcap : 2/(m:ℝ) ≤ 4*√(meshWidth 0 N) := (div_le_iff₀ hn).mpr
    (by linarith [(div_le_iff₀ (by positivity : 0 < 2*√(meshWidth 0 N))).mp hsize])
  refine ⟨?_,⟨fun i => (hb i).1,ha⟩,fun i => (hb i).2.trans hcap,hfar⟩
  apply le_trans _ (launchRaw_sum hc hw hdist hp Y)
  calc
    1/(4*√(meshWidth 0 N)) = 1/(2*√(meshWidth 0 N))/2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hsize (by norm_num)

end Law

section Schedule

variable {J : Finset (Fin L)}

/-- One pair of distinct labels per step and grid column. Eligibility can
change with the interaction position without allocating additional labels. -/
structure Schedule (H : ℝ) (N : ℕ) (S : Finset κ) (J : Finset (Fin L)) where
  d : LaunchTable H N S
  a : LaunchSlot H N ≃ J

namespace Schedule

def ofCard (hd : Fintype.card κ = S.card + ⌈H/meshWidth 0 N⌉₊*(24*N))
    (ha : J.card = ⌈H/meshWidth 0 N⌉₊*(24*N)) : Schedule H N S J :=
  ⟨LaunchTable.ofCard hd,Fintype.equivOfCardEq (by
    simp [LaunchSlot,LaunchBatch,ha])⟩

variable (M : Schedule H N S J) (j : LaunchBatch H N)

def ordinary (x : ℝ) : Fin (pool H N (launchTime j) x).card ↪ κ where
  toFun i := M.d.grid (j,poolIndex H N (launchTime j) x i)
  inj' := fun _ _ h => (poolIndex H N (launchTime j) x).injective
    (congrArg Prod.snd (M.d.grid.injective (Subtype.ext h)))

def payer (x : ℝ) : Fin (pool H N (launchTime j) x).card ↪ Fin L where
  toFun i := M.a (j,poolIndex H N (launchTime j) x i)
  inj' := fun _ _ h => (poolIndex H N (launchTime j) x).injective
    (congrArg Prod.snd (M.a.injective (Subtype.ext h)))

omit [Fintype κ] in
theorem ordinary_spec (i : Fin (pool H N (launchTime j) x).card) :
    M.ordinary j x i ∉ S ∧ M.d.time (M.ordinary j x i) = launchTime j ∧
    M.d.center (M.ordinary j x i) = poolCenter H N (launchTime j) x i := by
  have hi := (M.d.grid (j,poolIndex H N (launchTime j) x i)).property
  have he : M.ordinary j x i = (M.d.grid (j,poolIndex H N (launchTime j) x i)).val := rfl
  rw [he]
  refine ⟨hi,?_,?_⟩
  · rw [LaunchTable.time,dite_eq_left hi,Subtype.coe_eta,Equiv.symm_apply_apply]
  · rw [LaunchTable.center,dite_eq_left hi,Subtype.coe_eta,Equiv.symm_apply_apply]
    rfl

def alloc (H₀ : ℝ → ℝ) (x : ℝ) (Y : Fin (Fintype.card S) → ℝ) :
    (Fin L → ℝ) × (κ → ℝ) :=
  let p := launchWeight H₀ (meshWidth 0 N) (poolCenter H N (launchTime j) x) Y
  (sendSplit (M.payer j x) p, sendSplit (M.ordinary j x) p)

omit [Fintype κ] in
theorem continuous_alloc (hc : IsCutProfile H₀) (hw : 0 < meshWidth 0 N)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (hs : s ∈ Ico (launchTime j) (launchTime j + meshWidth 0 N)) (hx : InGate H s x) :
    Continuous (M.alloc j H₀ x) := by
  have hp := (pool_law hc hw hf hs hx).1
  unfold alloc sendSplit
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;>
    apply continuous_finsetSum <;> intro k _ <;>
    exact ((continuous_apply k).comp hp).mul continuous_const

def Routed (H₀ : ℝ → ℝ) (x : ℝ) (Y : Fin (Fintype.card S) → ℝ)
    (Q : JointBook (Fin L) κ ν) : Prop := (Q.u,Q.w) = M.alloc j H₀ x Y

omit [Fintype κ] [Fintype ν] in
theorem paired {Q : JointBook (Fin L) κ ν} {Y : Fin (Fintype.card S) → ℝ}
    (hc : IsCutProfile H₀) (hw : 0 < meshWidth 0 N)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (hs : s ∈ Ico (launchTime j) (launchTime j + meshWidth 0 N)) (hx : InGate H s x)
    (hr : M.Routed j H₀ x Y Q) : Q.Paired := by
  refine ⟨_,inferInstance,M.payer j x,M.ordinary j x,_,((pool_law hc hw hf hs hx).2 Y).2.1,
    ?_,congrArg Prod.snd hr⟩
  have h := congrArg Prod.fst hr
  simp only [alloc] at h
  rw [h]
  congr 1
  exact Subsingleton.elim _ _

end Schedule
end Schedule

section Routes

variable {J : Finset (Fin L)}

namespace Schedule

variable (M : Schedule H N S J)

/-- At ineligible points use any common probability law supported on a slot.
All associated transaction amounts are zero there. The dummy label is
chosen deterministically from the first column of this step. -/
def allocAt (j : LaunchBatch H N) (hN : 0 < N) (H₀ : ℝ → ℝ) (s x : ℝ)
    (Y : Fin (Fintype.card S) → ℝ) : (Fin L → ℝ) × (κ → ℝ) :=
  if InGate H s x then M.alloc j H₀ x Y else
    let b : LaunchSlot H N := (j,⟨0,by omega⟩)
    (atomSplit (M.a b).val,atomSplit (M.d.grid b).val)

omit [Fintype κ] in
theorem continuous_allocAt (j : LaunchBatch H N) (hN : 0 < N)
    (hc : IsCutProfile H₀) (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (hs : s ∈ Ico (launchTime j) (launchTime j + meshWidth 0 N)) :
    Continuous (M.allocAt j hN H₀ s x) := by
  unfold allocAt
  by_cases hx : InGate H s x
  · simp only [ite_eq_left hx]
    exact M.continuous_alloc j hc (mesh_width_pos 0 hN) hf hs hx
  · simp only [ite_eq_right hx]
    exact continuous_const

omit [Fintype κ] [Fintype ν] in
theorem pairedAt {Q : JointBook (Fin L) κ ν} {Y : Fin (Fintype.card S) → ℝ}
    {j : LaunchBatch H N} {hN : 0 < N}
    (hc : IsCutProfile H₀) (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (hs : s ∈ Ico (launchTime j) (launchTime j + meshWidth 0 N))
    (hr : (Q.u,Q.w) = M.allocAt j hN H₀ s x Y) : Q.Paired := by
  by_cases hx : InGate H s x
  · rw [allocAt,ite_eq_left hx] at hr
    exact M.paired j hc (mesh_width_pos 0 hN) hf hs hx hr
  · rw [allocAt,ite_eq_right hx] at hr
    let b : LaunchSlot H N := (j,⟨0,by omega⟩)
    have ha : Q.u = atomSplit (M.a b).val := congrArg Prod.fst hr
    have hd : Q.w = atomSplit (M.d.grid b).val := congrArg Prod.snd hr
    refine ⟨Unit,inferInstance,fun _ => (M.a b).val,fun _ => (M.d.grid b).val,
      fun _ => 1,⟨by simp,by simp⟩,?_,?_⟩
    · ext l
      by_cases he : (M.a b).val = l <;> simp [ha,sendSplit,atomSplit,he]
    · ext i
      simp [hd,sendSplit]

/-- Integral path updates at a fixed point, anchored at the prescribed grid
site. The ordinary coordinates in TrialBand are extended to the left of
the launch time at negative speed. Their physical waiting version is
defined below and gives the same densities and solved rows. -/
structure Anchored (M : Schedule H N S J) (F : MeshRun (Fin L) κ ν N n H) : Prop where
  forward : ∀ i ∉ S, ∀ u ∈ Icc (M.d.time i) H,
    F.d.X i u = M.d.center i +
      ∫ s in (M.d.time i)..u, F.v s (ld i)
  backward : ∀ b : LaunchSlot H N, ∀ u ∈ Icc 0 H,
    F.a.X (M.a b) u = launchCenter N b.2 +
      ∫ s in (launchTime b.1)..u, F.v s (la (M.a b))

omit [Fintype κ] [Fintype ν] in
theorem launch_at (hw : 0 < meshWidth 0 N) (h : M.Anchored F) {i : κ} (hi : i ∉ S) :
    F.d.X i (M.d.time i) = M.d.center i := by
  rw [h.forward i hi _ (left_mem_Icc.mpr (M.d.time_mem hw hi).2.le)]
  simp

omit [Fintype κ] [Fintype ν] in
theorem distinct (hw : 0 < meshWidth 0 N) (h : M.Anchored F) :
    DistinctSites F S M.d.time := by
  intro i hi j hj ht hn
  rw [M.launch_at hw h hi,ht, M.launch_at hw h hj]
  exact M.d.spacing hw hi hj ht hn

def principalAt (F : MeshRun (Fin L) κ ν N n H) (S : Finset κ) (j : LaunchBatch H N) :
    Fin (Fintype.card S) → ℝ :=
  fun i => F.d.X ((Fintype.equivFin S).symm i) (launchTime j)

theorem fromSites {Q : JointBook (Fin L) κ ν} {j : LaunchBatch H N} {hN : 0 < N}
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (hs : s ∈ Ico (launchTime j) (launchTime j + meshWidth 0 N))
    (h : M.Anchored F)
    (hg : issued Q ≠ 0 ∨ (∃ l, Q.amount l ≠ 0) → InGate H s x)
    (hr : (Q.u,Q.w) = M.allocAt j hN H₀ s x (principalAt F S j)) :
    FromSites F H₀ S J M.d.time s x Q := by
  intro ha
  have hx := hg ha
  have hw := mesh_width_pos 0 hN
  have ht := Ico_subset_Icc_self (launchTime_mem hw j)
  have he : (fun i => F.d.X (M.ordinary j x i) (launchTime j)) =
      poolCenter H N (launchTime j) x := by
    funext i
    obtain ⟨hi,he,hc⟩ := M.ordinary_spec j i
    have hp := M.launch_at hw h hi
    rw [he,hc] at hp
    exact hp
  refine ⟨launchTime j,ht,hs,_,M.ordinary j x,M.payer j x,(Fintype.equivFin S).symm,
    pool_size hw hf hs hx,?_,?_,?_⟩
  · intro i
    obtain ⟨hi,hh,_⟩ := M.ordinary_spec j i
    exact ⟨hi,hh,by rw [show F.d.X _ _ = _ from congrFun he i]; exact (poolCenter_spec i).2⟩
  · intro i
    let b : LaunchSlot H N := (j,poolIndex H N (launchTime j) x i)
    refine ⟨(M.a b).property,?_⟩
    have h₁ := h.backward b _ ht
    change F.a.X (M.a b) (launchTime j) = _
    rw [h₁,show F.d.X _ _ = _ from congrFun he i]
    simp [b,poolCenter]
  · rw [allocAt,ite_eq_left hx] at hr
    rw [he]
    exact ⟨congrArg Prod.snd hr,congrArg Prod.fst hr⟩

end Schedule

end Routes

section IntegratedSchedule

variable {J : Finset (Fin L)}

theorem measurable_pool_eq (H : ℝ) (N : ℕ) (t : ℝ) (B : Finset (Fin (24*N))) :
    MeasurableSet {z : ℝ × ℝ | pool H N t z.2 = B} := by
  have hm (i : Fin (24*N)) : MeasurableSet {z : ℝ × ℝ | i ∈ pool H N t z.2} := by
    by_cases hi : launchCenter N i + |t - H/2|/2 + 3*meshWidth 0 N ≤ H/8
    · simp only [pool,Finset.mem_filter,Finset.mem_univ,hi,true_and]
      have hh : Continuous (fun z : ℝ × ℝ => |z.2 - launchCenter N i|) := by fun_prop
      exact measurableSet_le hh.measurable measurable_const
    · simp [pool,hi]
  rw [show {z : ℝ × ℝ | pool H N t z.2 = B} =
      ⋂ i, {z : ℝ × ℝ | i ∈ pool H N t z.2 ↔ i ∈ B} by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Finset.ext_iff]]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ B
  · simpa only [hi,iff_true] using hm i
  · simp only [hi,iff_false]
    exact (hm i).compl

theorem measurable_gate (H : ℝ) :
    MeasurableSet {z : ℝ × ℝ | InGate H z.1 z.2} := by
  let f : ℝ × ℝ → ℝ := fun z => z.2 + |z.1 - H/2| / 2
  have hc : Continuous f := by unfold f; fun_prop
  rw [show {z : ℝ × ℝ | InGate H z.1 z.2} =
      (Prod.snd ⁻¹' Icc (-1/8:ℝ) (9/8)) ∩ (f ⁻¹' Iic (H/8)) by
    ext z
    exact ⟨fun h => ⟨h.mesh,h.gate⟩,fun h => ⟨h.1,h.2⟩⟩]
  exact (measurable_snd measurableSet_Icc).inter (hc.measurable measurableSet_Iic)

namespace Schedule

variable (M : Schedule H N S J)

omit [Fintype κ] in
theorem measurable_alloc (j : LaunchBatch H N) (H₀ : ℝ → ℝ) (Y : Fin (Fintype.card S) → ℝ) :
    Measurable (fun z : ℝ × ℝ => M.alloc j H₀ z.2 Y) := by
  let ins (B : Finset (Fin (24*N))) := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let g (B : Finset (Fin (24*N))) : (Fin L → ℝ) × (κ → ℝ) :=
    let p := launchWeight H₀ (meshWidth 0 N) (fun i => launchCenter N (ins B i).val) Y
    (sendSplit (fun i => (M.a (j,(ins B i).val)).val) p,
      sendSplit (fun i => (M.d.grid (j,(ins B i).val)).val) p)
  change Measurable (fun z : ℝ × ℝ => g (pool H N (launchTime j) z.2))
  intro A _
  rw [show (fun z : ℝ × ℝ => g (pool H N (launchTime j) z.2)) ⁻¹' A =
      ⋃ B : Finset (Fin (24*N)), {z : ℝ × ℝ | pool H N (launchTime j) z.2 = B ∧ g B ∈ A} by
    ext z
    simp]
  apply MeasurableSet.iUnion
  intro B
  by_cases h : g B ∈ A
  · simpa only [h,and_true] using measurable_pool_eq H N (launchTime j) B
  · simp [h]

omit [Fintype κ] in
theorem measurable_allocAt (j : LaunchBatch H N) (hN : 0 < N) (H₀ : ℝ → ℝ)
    (Y : Fin (Fintype.card S) → ℝ) :
    Measurable (fun z : ℝ × ℝ => M.allocAt j hN H₀ z.1 z.2 Y) := by
  unfold allocAt
  exact Measurable.ite (measurable_gate H) (M.measurable_alloc j H₀ Y) measurable_const

/-- Evaluate the actual rule with right-hand tie breaking at grid times,
using the input principal paths at the beginning of that step. -/
def routing (hN : 0 < N) (H₀ : ℝ → ℝ) (Y : κ → ℝ → ℝ) (z : ℝ × ℝ) :
    (Fin L → ℝ) × (κ → ℝ) :=
  if hs : z.1 ∈ Ico (0:ℝ) H then
    let j := (launchTime_step (mesh_width_pos 0 hN) hs).choose
    M.allocAt j hN H₀ z.1 z.2
      (fun i => Y ((Fintype.equivFin S).symm i) (launchTime j))
  else 0

omit [Fintype κ] in
theorem routing_step (hN : 0 < N) (H₀ : ℝ → ℝ) (Y : κ → ℝ → ℝ)
    {j : LaunchBatch H N} {z : ℝ × ℝ} (hs : z.1 ∈ Ico (0:ℝ) H)
    (hj : z.1 ∈ Ico (launchTime j) (launchTime j + meshWidth 0 N)) :
    M.routing hN H₀ Y z = M.allocAt j hN H₀ z.1 z.2
      (fun i => Y ((Fintype.equivFin S).symm i) (launchTime j)) := by
  have he := (launchTime_unique (mesh_width_pos 0 hN) hs).unique
    (launchTime_step (mesh_width_pos 0 hN) hs).choose_spec hj
  rw [routing,dite_eq_left hs]
  simp only [he]

omit [Fintype κ] in
theorem continuous_routing (hN : 0 < N) (hc : IsCutProfile H₀)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S)) (z : ℝ × ℝ) :
    Continuous (fun Y => M.routing hN H₀ Y z) := by
  by_cases hs : z.1 ∈ Ico (0:ℝ) H
  · obtain ⟨j,hj⟩ := launchTime_step (mesh_width_pos 0 hN) hs
    simp only [M.routing_step hN H₀ _ hs hj]
    exact (M.continuous_allocAt j hN hc hf hj).comp
      (continuous_pi fun i => (continuous_apply _).comp (continuous_apply _))
  · simp only [routing,dite_eq_right hs]
    exact continuous_const

omit [Fintype κ] in
theorem measurable_routing (hN : 0 < N) (H₀ : ℝ → ℝ) (Y : κ → ℝ → ℝ) :
    Measurable (M.routing hN H₀ Y) := by
  let E : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ico (0:ℝ) H
  let D (j : LaunchBatch H N) : Set (ℝ × ℝ) :=
    Prod.fst ⁻¹' Ico (launchTime j) (launchTime j + meshWidth 0 N)
  let f (j : LaunchBatch H N) := fun z : ℝ × ℝ => M.allocAt j hN H₀ z.1 z.2
    (fun i => Y ((Fintype.equivFin S).symm i) (launchTime j))
  intro A hA
  have hE : MeasurableSet E := measurable_fst measurableSet_Ico
  have hD (j) : MeasurableSet (D j) := measurable_fst measurableSet_Ico
  have hF (j) : MeasurableSet (f j ⁻¹' A) := M.measurable_allocAt j hN H₀ _ hA
  rw [show (M.routing hN H₀ Y) ⁻¹' A =
      (E ∩ ⋃ j, D j ∩ (f j ⁻¹' A)) ∪ (Eᶜ ∩ {z | 0 ∈ A}) by
    ext z
    constructor
    · intro h
      by_cases hs : z.1 ∈ Ico (0:ℝ) H
      · obtain ⟨j,hj⟩ := launchTime_step (mesh_width_pos 0 hN) hs
        change M.routing hN H₀ Y z ∈ A at h
        rw [M.routing_step hN H₀ Y hs hj] at h
        exact Or.inl ⟨hs,mem_iUnion.mpr ⟨j,hj,h⟩⟩
      · right
        refine ⟨hs,?_⟩
        simpa [routing,hs] using h
    · rintro (⟨hs,h⟩|⟨hs,h⟩)
      · obtain ⟨j,hj,hf⟩ := mem_iUnion.mp h
        change M.routing hN H₀ Y z ∈ A
        rw [M.routing_step hN H₀ Y (j:=j) hs hj]
        exact hf
      · change M.routing hN H₀ Y z ∈ A
        change z.1 ∉ Ico (0:ℝ) H at hs
        rw [routing,dite_eq_right hs]
        exact h]
  refine (hE.inter (MeasurableSet.iUnion fun j => (hD j).inter (hF j))).union
    (hE.compl.inter ?_)
  by_cases h : 0 ∈ A <;> simp [h]

end Schedule
end IntegratedSchedule

section Table

/-- The flag and the three local matrix solves in (7.11). No normalization
or common-distribution hypothesis is included. -/
structure MatrixRows (P : JointBook (Fin L) κ ν) (h B : ℝ)
    (a : Fin L → ℝ) (d : κ → ℝ) (k : ν → ℝ) (M : Labels (Fin L) κ ν → GasMatrix)
    (Tad : Fin L → κ → GasMatrix) (Tak : Fin L → ν → GasMatrix) (Tkd : ν → κ → GasMatrix) : Prop where
  flag : ∀ l i, P.D l i = 0 ∨ P.D l i = 1
  ad : ∀ l i, SolvedEntry h B 1 (a l) (d i) (P.D l i) (P.ad l i) (P.yad l i)
    (M (la l)) (sumColumn M P.send) (M (ld i)) (M (lk P.dest)) (Tad l i)
  ak : ∀ l r, SolvedEntry h B 1 (a l) (k r) 0 (P.ak l r) (P.yak l r)
    (M (la l)) (sumColumn M P.send) (sumColumn M P.send) (M (lk r)) (Tak l r)
  kd : ∀ r i, SolvedEntry h B (-1) (k r) (d i) 0 (P.kd r i) (P.ykd r i)
    (sumColumn M P.pay) (M (ld i)) (M (ld i)) (M (lk r)) (Tkd r i)


/-- Inactive transactions and the local contact index on active cells. -/
structure Mask (H s x : ℝ) (Q : JointBook (Fin L) κ ν)
    (r : Fin (10*N) ≃ ν) (Tad : Fin L → κ → GasMatrix) : Prop where
  off : ¬ InGate H s x →
    Q.ad = 0 ∧ Q.ak = 0 ∧ Q.kd = 0 ∧ Q.yad = 0 ∧ Tad = 0
  cell : InGate H s x → x ∈ meshCell 0 N (r.symm Q.dest).val

variable {J : Finset (Fin L)} {M : Schedule H N S J}

theorem Mask.active {Q : JointBook (Fin L) κ ν} {Tad : Fin L → κ → GasMatrix}
    (h : Mask H s x Q r Tad) : issued Q ≠ 0 ∨ (∃ i, Q.amount i ≠ 0) → InGate H s x := by
  intro hn
  by_contra hx
  obtain ⟨ha,hb,hc,_⟩ := h.off hx
  simp [issued,JointBook.amount,ha,hb,hc] at hn

/-- Trial data satisfying the time-integrated path update and the actual
distribution rule. In this specification the ordinary launch times, clearance,
number of choices, cap, pairing and contact-site distance are not inputs. -/
structure TableRun (γ V T : ℝ) (F : MeshRun (Fin L) κ ν N n H)
    (H₀ φ : ℝ → ℝ) (r : Fin (10*N) ≃ ν) (S : Finset κ)
    (y : ν → ℝ) (J : Finset (Fin L)) (M : Schedule H N S J) : Prop where
  motion : BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R
  plan : Shapes F.a F.d F.k y φ (meshWidth 0 N)
  speed : SharedSpeed F.a H₀ (meshWidth 0 N)
  rows : ∀ l, Measurable (fun z : ℝ × ℝ => (F.P z.1 z.2).rate l)
  obs : F.Observables γ
  bd : F.d.Balances (spaceRate F.P ∘ ld)
  bk : F.k.Balances (spaceRate F.P ∘ lk)
  initial : bandsMass F.a F.d F.k 0 ≤ V
  generators : MeshGenerators γ F H₀ S
  centers : ∀ᵐ t ∂dx H, CenterFlow F t
  continuous : ContinuousOn (Function.uncurry F.U) (Icc 0 H ×ˢ Icc (0:ℝ) 1)
  signs : ∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0
  starts : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → meshWidth 0 N < |F.d.X i 0 - F.d.X j 0|
  horizon : H * √(meshWidth 0 N) ≤ 1/2
  principal : PrincipalMotion γ F S
  waves : WaveMotion γ F H₀
  fine : meshWidth 0 N ≤ launchResolution (Fintype.card S)
  mesh : 0 < N
  anchors : M.Anchored F
  zero : ∀ i ∉ S, F.d.m i 0 = 0
  velocity : ∀ i ∉ S, ∀ᵐ t ∂volume.restrict (Icc (M.d.time i) H),
    F.v t (ld i) = -acousticC γ (log (pressure γ (F.U t (F.d.X i t))))
      (entropy γ (F.U t (F.d.X i t)))
  weights : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x,
    ∃ Q : JointBook (Fin L) κ ν, ∃ Tad Tak Tkd,
      (F.P s x).rate = Q.jointRate ∧
      MatrixRows Q (stateMatrix γ (reference γ) 0 0) T
        (F.a.labelDensity s x) (F.d.labelDensity s x) (F.k.labelDensity s x)
        (meshColumns γ F H₀ S s) Tad Tak Tkd ∧
      (Q.u,Q.w) = M.routing mesh H₀ F.d.X (s,x) ∧
      Mask H s x Q r Tad ∧
      (InGate H s x ∨ x ∈ Ioo (0:ℝ) 1 → Targets γ F H₀ r s x Tad Tak Tkd)
  backwards : ∀ l ∈ J, ∀ t ∈ Icc 0 H,
    F.a.m l t = max (-(∫ s in t..H, spaceRate F.P (la l) s)) 0
  forwards : ∀ l ∉ J, ∀ t ∈ Icc 0 H,
    F.a.m l t = max (F.a.signedMass (spaceRate F.P ∘ la) l t) 0


theorem TableRun.sites (hc : IsCutProfile H₀)
    (hcells : ∀ i, y (r i) = meshCenter N i)
    (u : TableRun γ V T F H₀ φ r S y J M) :
    SiteRun γ V T F H₀ φ r S y J M.d.time := by
  have hw := mesh_width_pos 0 u.mesh
  refine ⟨u.motion,u.plan,u.speed,u.rows,u.obs,u.bd,u.bk,u.initial,u.generators,u.centers,
    u.continuous,u.signs,u.starts,u.horizon,u.principal,u.waves,u.fine,
    fun i hi => Ico_subset_Icc_self (M.d.time_mem hw hi),M.distinct hw u.anchors,
    u.zero,u.velocity,?_,u.backwards,u.forwards⟩
  have hm : ∀ᵐ s ∂volume.restrict (Icc 0 H), s ∈ Ioo 0 H := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [u.weights,hm] with s hs ht
  obtain ⟨j,hj,_⟩ := launchTime_unique hw (Ioo_subset_Ico_self ht)
  filter_upwards [hs] with x hx
  obtain ⟨Q,Tad,Tak,Tkd,hr,hm,hd,hmask,htarget⟩ := hx
  rw [M.routing_step u.mesh H₀ F.d.X (z:=(s,x)) (Ioo_subset_Ico_self ht) hj] at hd
  refine ⟨Q,Tad,Tak,Tkd,hr,⟨M.pairedAt hc u.fine hj hd,hm.flag,hm.ad,hm.ak,hm.kd⟩,
    M.fromSites u.fine hj u.anchors hmask.active hd,?_,?_,fun hi => htarget (.inr hi)⟩
  · intro l i
    by_cases hg : InGate H s x
    · exact Or.inr ((htarget (.inl hg)).ad l i)
    · exact Or.inl (by rw [(hmask.off hg).2.2.2.2]; rfl)
  · intro hn
    have hg : InGate H s x := by
      by_contra h
      simp [(hmask.off h).2.2.2.1] at hn
    have hdist := (meshCenter_half N _).mp (hmask.cell hg)
    rwa [← hcells,Equiv.apply_symm_apply] at hdist

end Table
/-- All rate and geometry witnesses refer to the same solved rows,
including the launch-time averages, projected targets and clipped
terminal-value mass updates. No weak residual is postulated. -/
theorem estimates_of_table {C : ℝ} (hT : 0 < T)
    (hg : 1 < γ) (hh : 0 < H) (hc : IsCutProfile H₀)
    (hC : 0 < C) :
    ∃ δ A M K a : ℝ, 0 < δ ∧ 0 < A ∧ 0 < M ∧ 0 < K ∧ 0 < a ∧
      ∀ V ∈ Ioc (0:ℝ) δ, ∃ D : Test → ℝ,
      ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {N k n d : ℕ}
        {F : MeshRun (Fin d) κ ν k n H} {r : Fin (10*k) ≃ ν}
        {S : Finset κ} {y : ν → ℝ} {J : Finset (Fin d)} {B : Schedule H k S J}
        {φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {W : Fin (10*k) → ℝ}
        {b σ h c G : ℝ},
      σ*b^3 ≤ 1 → TableRun γ V T F H₀ φ r S y J B →
      AssignedGrid γ F H₀ φ r y N z P W b σ C K a h c G →
      (∀ t ∈ Icc 0 H, Near 1 (reference γ) (A*V) (F.U t)) ∧
      EntropyBudget γ 1 H (reference γ) (A*V^3) F.U ∧
      TrialEstimate γ H (M*V) (reverseError (meshWidth 0 k) N 0) D F.U := by
  obtain ⟨δ,A,M,K,a,hδ,hA,hM,hK,ha,hr⟩ := estimates_of_sites hT hg hh hc hC
  refine ⟨δ,A,M,K,a,hδ,hA,hM,hK,ha,?_⟩
  intro V hV
  obtain ⟨D,hD⟩ := hr V hV
  refine ⟨D,?_⟩
  intro κ ν _ _ N k n d F r S y J B φ z P W b σ h c G hscale u e
  exact hD hscale (u.sites hc e.centers) e

section Waiting

variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace Schedule

def waiting (M : Schedule H N S J) (F : MeshRun (Fin L) κ ν N n H)
    (i : κ) (s : ℝ) : ℝ := F.d.X i (max s (M.d.time i))

omit [Fintype κ] [Fintype ν] in
theorem waiting_update (h : M.Anchored F) (hw : 0 < meshWidth 0 N)
    {i : κ} (hi : i ∉ S) (hs : s ∈ Icc 0 H) :
    M.waiting F i s = M.d.center i +
      ∫ t in (M.d.time i)..(max s (M.d.time i)), F.v t (ld i) :=
  h.forward i hi _ ⟨le_max_right _ _,max_le hs.2 (M.d.time_mem hw hi).2.le⟩

omit [Fintype κ] [Fintype ν] in
theorem waiting_eq (h : M.Anchored F) (hw : 0 < meshWidth 0 N)
    {i : κ} (hi : i ∉ S) (hs : s ≤ M.d.time i) :
    M.waiting F i s = M.d.center i := by
  rw [waiting,max_eq_right hs,M.launch_at hw h hi]

omit [Fintype κ] in
theorem started (hs : 0 ≤ s) {i : κ} (hi : i ∈ S) : M.d.time i ≤ s := by
  simpa [LaunchTable.time,hi] using hs

omit [Fintype κ] in
theorem no_share (M : Schedule H N S J) (hN : 0 < N) (H₀ : ℝ → ℝ)
    (Y : κ → ℝ → ℝ) {i : κ} (hi : s < M.d.time i) :
    (M.routing hN H₀ Y (s,x)).2 i = 0 := by
  by_cases hs : s ∈ Ico (0:ℝ) H
  · obtain ⟨j,hj⟩ := launchTime_step (mesh_width_pos 0 hN) hs
    rw [M.routing_step hN H₀ Y (z:=(s,x)) hs hj]
    by_cases hx : InGate H s x
    · simp only [allocAt,ite_eq_left hx,alloc,sendSplit]
      apply Finset.sum_eq_zero
      intro a _
      have hne : M.ordinary j x a ≠ i := by
        rintro rfl
        exact hi.not_ge ((M.ordinary_spec j a).2.1.le.trans hj.1)
      simp [atomSplit,hne]
    · let b : LaunchSlot H N := (j,⟨0,by omega⟩)
      have hne : (M.d.grid b).val ≠ i := by
        rintro rfl
        apply hi.not_ge
        rw [LaunchTable.time,dite_eq_left (M.d.grid b).property,Subtype.coe_eta,
          Equiv.symm_apply_apply]
        exact hj.1
      simp only [allocAt,ite_eq_right hx]
      exact ite_eq_right hne
  · simp [routing,hs]

omit [Fintype κ] [Fintype ν] in
theorem density_eq (hl : LaunchMotion γ F S M.d.time) (hs : s ∈ Icc 0 H) (i : κ) :
    F.d.m i s * F.d.φ i (x-M.waiting F i s) = F.d.labelDensity s x i := by
  by_cases hi : s < M.d.time i
  · have hne : i ∉ S := fun h => hi.not_ge (started hs.1 h)
    simp [TrialBand.labelDensity,hl.silent i hne s hs hi]
  · rw [waiting,max_eq_left (not_lt.mp hi)]
    rfl

/-- Column formula with the ordinary centres physically waiting. -/
def physicalColumns (M : Schedule H N S J) (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H)
    (H₀ : ℝ → ℝ) (s : ℝ) : Labels (Fin L) κ ν → GasMatrix :=
  let Z := fun y => stateMatrix γ (F.U s y)
  Sum.elim (Sum.elim (fun l => meshColumns γ F H₀ S s (la l))
    (fun i => if i ∈ S then
      principalColumn γ 1 Z (fun i j => if i = j then 1 else 0)
        (fun j => F.d.m j s) (fun j x => F.d.φ j (x-M.waiting F j s)) i
      else ordinaryColumn Z (fun x => F.d.φ i (x-M.waiting F i s)) (gasGenerator γ (-1) 0 (-1))))
    (fun k => meshColumns γ F H₀ S s (lk k))

omit [Fintype ν] in
theorem physical_ld (hl : LaunchMotion γ F S M.d.time) (hs : s ∈ Icc 0 H)
    {i : κ} (hi : M.d.time i ≤ s) :
    M.physicalColumns γ F H₀ s (ld i) = meshColumns γ F H₀ S s (ld i) := by
  simp only [physicalColumns,meshColumns,ld,Sum.elim_inl,Sum.elim_inr]
  by_cases h : i ∈ S
  · simp only [ite_eq_left h,principalColumn]
    congr 1
    funext x
    have he (r : ℝ) :
        blendField γ 1 (fun i j : κ => if i = j then 1 else 0)
          (fun j x => F.d.φ j (x-M.waiting F j s)) (Function.update (fun j => F.d.m j s) i r) x =
        blendField γ 1 (fun i j : κ => if i = j then 1 else 0)
          (fun j x => F.d.φ j (x-F.d.X j s)) (Function.update (fun j => F.d.m j s) i r) x := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : s < M.d.time j
      · have hn : j ∉ S := fun h => hj.not_ge (started hs.1 h)
        have hne : j ≠ i := fun he => hj.not_ge (he.symm ▸ hi)
        simp [Function.update_of_ne hne,hl.silent j hn s hs hj]
      · simp [waiting,max_eq_left (not_lt.mp hj)]
    rw [funext he]
  · simp only [ite_eq_right h,waiting,max_eq_left hi]

end Schedule

private theorem absent_entry {h B σ q d D f y : ℝ} {A O I C T : GasMatrix}
    (he : SolvedEntry h B σ q d D f y A O I C T)
    (hp : σ = 1 ∨ σ = -1) (hq : 0 ≤ q) (hd : d = 0) :
    f = 0 ∧ y = 0 ∧ T = 0 := by
  rcases he with he|⟨_,hA,hr,heq⟩
  · exact he
  obtain ⟨_,hf,hy⟩ := hr.coefficients heq hr.h_pos hA hq hd.ge hp
  rw [hd,mul_zero,abs_nonpos_iff] at hf
  rw [hf,abs_zero,mul_zero,abs_nonpos_iff] at hy
  exact ⟨hf,hy,by rw [← heq,hf,hy]; simp⟩

private theorem column_send {ι : Type} [Fintype ι] (Q : JointBook ι κ ν)
    (A : Labels ι κ ν → GasMatrix) : sumColumn A Q.send = ∑ i, Q.w i • A (ld i) :=
  send_column _ _ _

private theorem column_pay {ι : Type} [Fintype ι] (Q : JointBook ι κ ν)
    (A : Labels ι κ ν → GasMatrix) : sumColumn A Q.pay = ∑ l, Q.u l • A (la l) :=
  send_column _ _ _

/-- Individual unused columns can differ. They have zero weight in the
starred average and occur directly only in zero ad and kd transactions. -/
theorem MatrixRows.waiting {Q : JointBook (Fin L) κ ν} {Tad : Fin L → κ → GasMatrix}
    {Tak : Fin L → ν → GasMatrix} {Tkd : ν → κ → GasMatrix} {h : ℝ}
    (hl : LaunchMotion γ F S M.d.time) (hs : s ∈ Icc 0 H)
    (hw : ∀ i, s < M.d.time i → Q.w i = 0)
    (he : MatrixRows Q h T (F.a.labelDensity s x) (F.d.labelDensity s x) (F.k.labelDensity s x)
      (meshColumns γ F H₀ S s) Tad Tak Tkd) :
    MatrixRows Q h T (F.a.labelDensity s x) (F.d.labelDensity s x) (F.k.labelDensity s x)
      (M.physicalColumns γ F H₀ s) Tad Tak Tkd := by
  have hsend : sumColumn (M.physicalColumns γ F H₀ s) Q.send =
      sumColumn (meshColumns γ F H₀ S s) Q.send := by
    rw [column_send,column_send]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : s < M.d.time i
    · simp [hw i hi]
    · rw [Schedule.physical_ld hl hs (not_lt.mp hi)]
  have hpay : sumColumn (M.physicalColumns γ F H₀ s) Q.pay =
      sumColumn (meshColumns γ F H₀ S s) Q.pay := by
    rw [column_pay,column_pay]
    rfl
  have hz (i : κ) (hi : s < M.d.time i) : F.d.labelDensity s x i = 0 := by
    have hn : i ∉ S := fun h => hi.not_ge (Schedule.started hs.1 h)
    simp [TrialBand.labelDensity,hl.silent i hn s hs hi]
  refine ⟨he.flag,?_,?_,?_⟩
  · intro l i
    by_cases hi : s < M.d.time i
    · exact Or.inl (absent_entry (he.ad l i) (Or.inl rfl) (F.a.density_pos hs x l) (hz i hi))
    rw [hsend,Schedule.physical_ld hl hs (not_lt.mp hi)]
    exact he.ad l i
  · intro l r
    rw [hsend]
    exact he.ak l r
  · intro r i
    by_cases hi : s < M.d.time i
    · exact Or.inl (absent_entry (he.kd r i) (Or.inr rfl) (F.k.density_pos hs x r) (hz i hi))
    rw [hpay,Schedule.physical_ld hl hs (not_lt.mp hi)]
    exact he.kd r i

/-- Fixed points satisfy the same matrix solves when ordinary waves
actually wait at their site rather than following the zero-mass extension. -/
theorem TableRun.physical_rows (hc : IsCutProfile H₀)
    (hcells : ∀ i, y (r i) = meshCenter N i)
    (u : TableRun γ V T F H₀ φ r S y J M) :
    (∀ s ∈ Icc 0 H, ∀ x i, F.d.m i s * F.d.φ i (x-M.waiting F i s) =
      F.d.labelDensity s x i) ∧
    ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x,
    ∃ Q : JointBook (Fin L) κ ν, ∃ Tad Tak Tkd,
      (F.P s x).rate = Q.jointRate ∧
      MatrixRows Q (stateMatrix γ (reference γ) 0 0) T
        (F.a.labelDensity s x) (F.d.labelDensity s x) (F.k.labelDensity s x)
        (M.physicalColumns γ F H₀ s) Tad Tak Tkd ∧
      (Q.u,Q.w) = M.routing u.mesh H₀ F.d.X (s,x) ∧
      Mask H s x Q r Tad ∧
      (InGate H s x ∨ x ∈ Ioo (0:ℝ) 1 → Targets γ F H₀ r s x Tad Tak Tkd) := by
  have hl := (motion_and_starts (u.sites hc hcells).launched (mesh_width_pos 0 u.mesh) u.bd hc).1
  refine ⟨fun _ hs _ i => Schedule.density_eq hl hs i,?_⟩
  filter_upwards [u.weights,ae_restrict_mem measurableSet_Icc] with s hw hs
  filter_upwards [hw] with x hx
  obtain ⟨Q,Tad,Tak,Tkd,hr,he,hq,hm,ht⟩ := hx
  have hd : Q.w = (M.routing u.mesh H₀ F.d.X (s,x)).2 := congrArg Prod.snd hq
  exact ⟨Q,Tad,Tak,Tkd,hr,he.waiting hl hs (fun i hi => by
    rw [hd]; exact M.no_share u.mesh H₀ F.d.X hi),hq,hm,ht⟩

end Waiting

end Glass.Reverse12.Weighted
