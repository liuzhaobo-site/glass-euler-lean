import RateMap12
import Mathlib.MeasureTheory.Function.Floor
import Paper.Sections.CorrectionField

/-! The raw data of the finite solver at the actual mesh. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ} {p : State}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap


variable {a b δ : ℝ}

def Calibrated (γ h₀ δ c C : ℝ) : Prop :=
  0 < h₀ ∧ 0 < δ ∧ 0 < c ∧ 0 < C ∧
    ∀ x y h : ℝ, |x| ≤ δ → |y| ≤ δ → h ∈ Icc (h₀/2) (2*h₀) →
    ∀ {ι : Type} (q v : ι → ℝ) (R : ι → GasMatrix) (i j : ι),
      v i - v j ∈ Icc (1/2:ℝ) 3 → 0 ≤ q i → 0 ≤ q j →
    let A := shockField γ (-1) x
    let D := shockField γ 1 y
    let K := gasGenerator γ 0 (-1) 0
    let z := mixB h q v R i j 0 1
    let B := Icc (c*q i*q j) (C*q i*q j)
    (R i = A → R j = D → -z ∈ B ∧ mixB h q v R i j = triLie 0 z 0) ∧
    (R i = A → R j = K → -z ∈ B ∧ mixB h q v R i j = triLie 0 z 0) ∧
    (R i = K → R j = D → z ∈ B ∧ mixB h q v R i j = triLie 0 z 0) 

theorem calibration (hg : 1 < γ) (hh : 0 < h) :
    ∃ δ a b, Calibrated γ h δ a b := by
  obtain ⟨δ,a,b,hd,ha,hb,hw⟩ := bracket_cost hg hh
  exact ⟨δ,a,b,hh,hd,ha,hb,hw⟩

structure Slice (γ V h δ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (s : ℝ) : Prop where
  control : ColumnControl γ V h (fun x => stateMatrix γ (F.U s x))
  scale : ∀ x, stateMatrix γ (F.U s x) 0 0 ∈ Icc (h/2) (2*h)
  mass : bandsMass F.a F.d F.k s ≤ 2*V
  plus : ∀ l, |F.m s (la l)| ≤ δ ∧ F.R s (la l) = shockField γ (-1) (F.m s (la l))
  minus : ∀ i, |F.m s (ld i)| ≤ δ ∧ F.R s (ld i) = shockField γ 1 (F.m s (ld i))
  fixed : ∀ r, F.R s (lk r) = gasGenerator γ 0 (-1) 0 ∧ F.v s (lk r) = 0
  right : ∀ l, F.v s (la l) ∈ Icc (1/2:ℝ) (3/2)
  left : ∀ i, F.v s (ld i) ∈ Icc (-3/2:ℝ) (-1/2)

theorem Slice.columns (hg : 1 < γ) (hc : IsCutProfile H₀)
    (ht : s ∈ Icc 0 H) (e : Slice γ V h δ F s) (S : Finset κ) :
    let U := meshColumns γ F H₀ S s
    (∀ l, CloseColumn γ h 1 0 (-1) (U (la l))) ∧
    (∀ i, CloseColumn γ h (-1) 0 (-1) (U (ld i))) ∧
    (∀ r, CloseColumn γ h 0 (-1) 0 (U (lk r))) := by
  have hs := bandsShape_spec F.a F.d F.k s
  have hb := e.mass
  unfold bandsMass at hb
  have ha : (∑ l, F.a.m l s) ≤ 2*V := by
    have h := F.a.label_total ht
    simp only [TrialBand.label_mass] at h
    linarith only [h,hb,F.d.nonneg_total ht,F.k.nonneg_total ht]
  have hd : (∑ i, F.d.m i s) ≤ 2*V := by
    have h := F.d.label_total ht
    simp only [TrialBand.label_mass] at h
    linarith only [h,hb,F.a.nonneg_total ht,F.k.nonneg_total ht]
  let p := groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0) s
  have hp (i j) : p i j ∈ Icc (0:ℝ) 1 := by
    by_cases h : i = j
    · simp [p,groupWeight,cutArray,h]
    simp only [p,groupWeight,cutArray,ite_eq_right h]
    exact hc.range _
  refine ⟨?_,?_,?_⟩
  · intro l
    exact controlled hg e.control (MassColumn.a p (fun j => F.a.m j s)
      (fun j x => F.a.φ j (x-F.a.X j s)) l hp (fun j => F.a.pos j s ht) ha
      (fun j => (hs (la j)).1) (fun j => (hs (la j)).2.1) (fun j => (hs (la j)).2.2))
  · intro i
    by_cases hi : i ∈ S
    · simp only [meshColumns,ld,Sum.elim_inl,Sum.elim_inr,ite_eq_left hi]
      exact controlled hg e.control (MassColumn.d (fun j => F.d.m j s)
        (fun j x => F.d.φ j (x-F.d.X j s)) i (fun j => F.d.pos j s ht) hd
        (fun j => (hs (ld j)).1) (fun j => (hs (ld j)).2.1) (fun j => (hs (ld j)).2.2))
    · simp only [meshColumns,ld,Sum.elim_inl,Sum.elim_inr,ite_eq_right hi]
      exact controlled hg e.control (MassColumn.simple _ _ _ _
        (Or.inl ⟨rfl,rfl,rfl⟩) (hs (ld i)).1 (hs (ld i)).2.1 (hs (ld i)).2.2)
  · intro r
    exact controlled hg e.control (MassColumn.simple _ _ _ _
      (Or.inr ⟨rfl,rfl,rfl⟩) (hs (lk r)).1 (hs (lk r)).2.1 (hs (lk r)).2.2)

def akTarget (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (r : Fin (10*N) ≃ ν) (s x : ℝ) (l : Fin L) (k : ν) :=
  runMixB γ F s x (la l) (lk k) -
    clipBall (‖runMixB γ F s x (la l) (lk k)‖/2)
      (cellCorrection γ F.a F.U H₀ N (r.symm k) l s x)

theorem Slice.loads (hg : 1 < γ) (hc : IsCutProfile H₀)
    (c : Calibrated γ h δ a b) (ht : s ∈ Icc 0 H) (e : Slice γ V h δ F s)
    (r : Fin (10*N) ≃ ν) (x : ℝ) :
    let p := F.a.labelDensity s x
    let q := F.d.labelDensity s x
    let k := F.k.labelDensity s x
    (∀ l i, Load γ a b 1 (p l) (q i) (runMixB γ F s x (la l) (ld i))) ∧
    (∀ l u, Load γ a b 1 (p l) (k u) (akTarget γ F H₀ r s x l u)) ∧
    (∀ u i, Load γ a b (-1) (k u) (q i) (runMixB γ F s x (lk u) (ld i))) := by
  have hp := F.a.density_pos ht x
  have hq := F.d.density_pos ht x
  have hk := F.k.density_pos ht x
  obtain ⟨_,hδ,ha,_,cal⟩ := c
  let Q := fun j => bandsQ F.a F.d F.k s j x
  refine ⟨?_,?_,?_⟩
  · intro l i
    have hv : F.v s (la l)-F.v s (ld i) ∈ Icc (1/2:ℝ) 3 := by
      constructor <;> linarith [(e.right l).1,(e.right l).2,(e.left i).1,(e.left i).2]
    obtain ⟨hz,he⟩ := (cal _ _ _ (e.plus l).1 (e.minus i).1 (e.scale x)
      Q (F.v s) (F.R s) _ _ hv (hp l) (hq i)).1 (e.plus l).2 (e.minus i).2
    apply bracket hz (le_trans (mul_nonneg (mul_nonneg ha.le (hp l)) (hq i)) hz.1)
    simpa using he
  · intro l u
    have hv : F.v s (la l)-F.v s (lk u) ∈ Icc (1/2:ℝ) 3 := by
      rw [(e.fixed u).2,sub_zero]
      exact ⟨(e.right l).1,by linarith [(e.right l).2]⟩
    obtain ⟨hz,he⟩ := (cal _ 0 _ (e.plus l).1 (by simpa using hδ.le) (e.scale x)
      Q (F.v s) (F.R s) _ _ hv (hp l) (hk u)).2.1 (e.plus l).2 (e.fixed u).1
    have hz' := le_trans (mul_nonneg (mul_nonneg ha.le (hp l)) (hk u)) hz.1
    apply projected hz hz' (by simpa using he)
      (cell_correction_field hg hc F.a F.U (r.symm u) l s x)
    have hnorm := congrArg (fun M : GasMatrix => ‖M‖) he
    simp only [third_norm,abs_of_nonpos (neg_nonneg.mp hz')] at hnorm
    exact (congrArg (fun r : ℝ => r/2) hnorm).le
  · intro u i
    have hv : F.v s (lk u)-F.v s (ld i) ∈ Icc (1/2:ℝ) 3 := by
      rw [(e.fixed u).2]
      constructor <;> linarith [(e.left i).1,(e.left i).2]
    obtain ⟨hz,he⟩ := (cal 0 _ _ (by simpa using hδ.le) (e.minus i).1 (e.scale x)
      Q (F.v s) (F.R s) _ _ hv (hk u) (hq i)).2.2 (e.fixed u).1 (e.minus i).2
    apply bracket hz (le_trans (mul_nonneg (mul_nonneg ha.le (hk u)) (hq i)) hz.1)
    simpa using he

section Grid

/-- The right-hand cell at an interior tie, capped at the last centre at
the final endpoint. -/
def localIndex (hN : 0 < N) (x : ℝ) : Fin (10*N) :=
  ⟨min ⌊(x+1/8)/(meshWidth 0 N)⌋₊ (10*N-1),by omega⟩

theorem localIndex_measurable (hN : 0 < N) :
    Measurable (fun z : ℝ × ℝ => (localIndex hN z.2).val) := by
  unfold localIndex
  exact (((measurable_snd.add measurable_const).div measurable_const).nat_floor).min
    measurable_const

theorem localIndex_mem (hN : 0 < N) (hx : x ∈ Icc (-1/8:ℝ) (9/8)) :
    x ∈ meshCell 0 N (localIndex hN x).val := by
  have hw := mesh_width_pos 0 hN
  have hr := Nat.floor_le (div_nonneg (show 0 ≤ x+1/8 by linarith [hx.1]) hw.le)
  have hu := Nat.lt_floor_add_one ((x+1/8)/meshWidth 0 N)
  rw [meshCell,mem_Icc]
  constructor
  · have hi : ((localIndex hN x).val:ℝ) ≤ ⌊(x+1/8)/meshWidth 0 N⌋₊ :=
      Nat.cast_le.mpr (min_le_left _ _)
    unfold meshEdge
    linarith [(le_div_iff₀ hw).mp (hi.trans hr)]
  · by_cases h : ⌊(x+1/8)/meshWidth 0 N⌋₊ ≤ 10*N-1
    · simp only [meshEdge,localIndex,min_eq_left h,Nat.cast_add,Nat.cast_one]
      linarith [(div_lt_iff₀ hw).mp hu]
    · have he : (localIndex hN x).val + 1 = 10*(0+1)*N := by
        simp only [localIndex,min_eq_right (le_of_not_ge h)]
        omega
      rw [he,(mesh_geometry 0 hN).2.2.1]
      exact hx.2

def openFrame (H : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ico (0:ℝ) H ∧ InGate H z.1 z.2}

theorem measurable_openFrame (H : ℝ) : MeasurableSet (openFrame H) :=
  (measurable_fst measurableSet_Ico).inter (measurable_gate H)

def meshData (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H)
    (H₀ : ℝ → ℝ) (r : Fin (10*N) ≃ ν) (M : Schedule H N S J) (hN : 0 < N)
    (D : Fin L → κ → ℝ) (z : ℝ × ℝ) : Data L κ ν where
  u := (M.routing hN H₀ F.d.X z).1
  w := (M.routing hN H₀ F.d.X z).2
  dest := r (localIndex hN z.2)
  D := D
  col := meshColumns γ F H₀ S z.1
  Tad := fun l i => if z ∈ openFrame H then runMixB γ F z.1 z.2 (la l) (ld i) else 0
  Tak := fun l k => if z ∈ openFrame H then akTarget γ F H₀ r z.1 z.2 l k else 0
  Tkd := fun k i => if z ∈ openFrame H then runMixB γ F z.1 z.2 (lk k) (ld i) else 0

variable {D : Fin L → κ → ℝ} {j : LaunchBatch H N} {hN : 0 < N} {z : ℝ × ℝ}

theorem ready (hg : 1 < γ) (hc : IsCutProfile H₀)
    (c : Calibrated γ h δ a b) (hD : ∀ l i, D l i = 0 ∨ D l i = 1)
    (hs : z.1 ∈ Ico (0:ℝ) H) (e : Slice γ V h δ F z.1)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S)) :
    Data.Ready γ h a b (meshData γ F H₀ r M hN D z)
      (F.a.labelDensity z.1 z.2) (F.d.labelDensity z.1 z.2) (F.k.labelDensity z.1 z.2) := by
  let d := meshData γ F H₀ r M hN D z
  have ht := Ico_subset_Icc_self hs
  obtain ⟨ca,cd,ck⟩ := e.columns hg hc ht S
  obtain ⟨ad,ak,kd⟩ := e.loads hg hc c ht r z.2
  obtain ⟨j,hj⟩ := launchTime_step (mesh_width_pos 0 hN) hs
  have hw : (d.book.u,d.book.w) = M.routing hN H₀ F.d.X z := rfl
  rw [M.routing_step hN H₀ F.d.X hs hj] at hw
  have hp := (M.pairedAt hc hf hj hw).full
  refine ⟨c.1,c.2.2.1,c.2.2.2.1,hp.1,hp.2,hD,ca,cd,ck,F.a.density_pos ht z.2,
    F.d.density_pos ht z.2,F.k.density_pos ht z.2,?_,?_,?_⟩
  · intro l i
    simp only [meshData]
    split
    · exact ad l i
    · exact Or.inl rfl
  · intro l k
    simp only [meshData]
    split
    · exact ak l k
    · exact Or.inl rfl
  · intro k i
    simp only [meshData]
    split
    · exact kd k i
    · exact Or.inl rfl

theorem solved (hg : 1 < γ) (hc : IsCutProfile H₀)
    (c : Calibrated γ h δ a b) (hD : ∀ l i, D l i = 0 ∨ D l i = 1)
    (hs : z.1 ∈ Ico (0:ℝ) H) (e : Slice γ V h δ F z.1)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S)) :
    let d := meshData γ F H₀ r M hN D z
    MatrixRows d.book h b (F.a.labelDensity z.1 z.2) (F.d.labelDensity z.1 z.2)
      (F.k.labelDensity z.1 z.2) (meshColumns γ F H₀ S z.1) d.Tad d.Tak d.Tkd ∧
    (d.book.u,d.book.w) = M.routing hN H₀ F.d.X z ∧
    Mask H z.1 z.2 d.book r d.Tad ∧
    (InGate H z.1 z.2 → Targets γ F H₀ r z.1 z.2 d.Tad d.Tak d.Tkd) := by
  refine ⟨(ready (r:=r) (M:=M) (hN:=hN) hg hc c hD hs e hf).solve,rfl,⟨?_,?_⟩,?_⟩
  · intro h
    have hn : z ∉ openFrame H := fun hm => h hm.2
    simp [Data.book,Data.ad,Data.ak,Data.kd,Row.flow,Row.contact,force,entropyRate,meshData,hn]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · intro h
    simpa only [Data.book,meshData,Equiv.symm_apply_apply] using localIndex_mem hN h.mesh
  · intro h
    have ho : z ∈ openFrame H := ⟨hs,h⟩
    constructor
    · intro l i
      simp [meshData,ho]
    · intro k i
      simp [meshData,ho]
    · intro u l
      simp only [meshData,ite_eq_left ho,akTarget,Equiv.symm_apply_apply]
      rfl

end Grid

section FamilyData

variable {X : Type} [TopologicalSpace X] {G : X → MeshRun (Fin L) κ ν N n H}
    {D : Fin L → κ → ℝ} {hN : 0 < N}

def trialQ (G : X → MeshRun (Fin L) κ ν N n H)
    (e : Labels (Fin L) κ ν) (p : X × ℝ × ℝ) : ℝ :=
  bandsQ (G p.1).a (G p.1).d (G p.1).k p.2.1 e p.2.2

/-- The coefficient-level continuity assumptions apply before routing
and before solving (7.11). The exceptional set need not be uniform in v. -/
structure TrialData (γ H V h δ : ℝ) (G : X → MeshRun (Fin L) κ ν N n H)
    (H₀ : ℝ → ℝ) (S : Finset κ) : Prop where
  observables : ∀ v, (G v).Observables γ
  slices : ∀ v s, s ∈ Ico (0:ℝ) H → Slice γ V h δ (G v) s
  paths : Continuous (fun v => (G v).d.X)
  densities : ∀ e, ContinuousOn (trialQ G e)
    (univ ×ˢ (Icc (0:ℝ) H ×ˢ Icc (-1/8:ℝ) (9/8)))
  state : ∀ v, ∀ᵐ z ∂plane, ContinuousAt
    (fun u => stateMatrix γ ((G u).U z.1 z.2)) v
  velocity : ∀ v e, ∀ᵐ z ∂plane, ContinuousAt (fun u => (G u).v z.1 e) v
  generators : ∀ v e, ∀ᵐ z ∂plane, ContinuousAt (fun u => (G u).R z.1 e) v
  columns : ∀ v e, ∀ᵐ z ∂plane, ContinuousAt
    (fun u => meshColumns γ (G u) H₀ S z.1 e) v
  correction : ∀ v j l, ∀ᵐ z ∂plane, ContinuousAt
    (fun u => cellCorrection γ (G u).a (G u).U H₀ N j l z.1 z.2) v

namespace TrialData

variable (g : TrialData γ H V h δ G H₀ S)

include g in
theorem qbound [CompactSpace X] :
    ∃ C : ℝ, ∀ v z, z ∈ frame H → ∀ e, |trialQ G e (v,z)| ≤ C := by
  have hc : IsCompact ((univ : Set X) ×ˢ (Icc (0:ℝ) H ×ˢ Icc (-1/8:ℝ) (9/8))) :=
    isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  choose C hC using fun e => hc.exists_bound_of_continuousOn (g.densities e)
  refine ⟨∑ e, |C e|,?_⟩
  intro v z hz e
  have hb : |trialQ G e (v,z)| ≤ C e := by
    rw [← Real.norm_eq_abs]
    exact hC e (v,z) ⟨mem_univ _,Ico_subset_Icc_self hz.1,hz.2⟩
  exact (hb.trans (le_abs_self _)).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ e))

include g in
theorem qcont (e : Labels (Fin L) κ ν) {z : ℝ × ℝ} (hz : z ∈ openFrame H) :
    Continuous (fun v => bandsQ (G v).a (G v).d (G v).k z.1 e z.2) :=
  (g.densities e).comp_continuous (continuous_id.prodMk continuous_const)
    (fun _ => ⟨mem_univ _,Ico_subset_Icc_self hz.1,hz.2.mesh⟩)

include g in
theorem mix (e i : Labels (Fin L) κ ν) (v : X) :
    ∀ᵐ z ∂plane, z ∈ openFrame H → ContinuousAt
      (fun u => runMixB γ (G u) z.1 z.2 e i) v := by
  filter_upwards [g.state v,g.velocity v e,g.velocity v i,
    g.generators v e,g.generators v i] with z hz he hi h₁ h₂
  intro h
  have hh : Continuous (fun Z : GasMatrix => Z 0 0) := continuous_id.matrix_elem _ _
  exact ((((hh.continuousAt.comp hz).mul (he.sub hi)).mul
    (g.qcont e h).continuousAt).mul (g.qcont i h).continuousAt).smul
      ((h₁.mul h₂).sub (h₂.mul h₁))

private theorem restrict_regular {f : X → ℝ × ℝ → GasMatrix}
    (hm : ∀ v, Measurable (f v))
    (hc : ∀ v, ∀ᵐ z ∂plane, z ∈ openFrame H → ContinuousAt (fun u => f u z) v) :
    Regular (fun v z => if z ∈ openFrame H then f v z else 0) := by
  refine ⟨fun v => Measurable.ite (measurable_openFrame H) (hm v) measurable_const,?_⟩
  intro v
  filter_upwards [hc v] with z hz
  by_cases ho : z ∈ openFrame H
  · simp only [ite_eq_left ho]
    exact hz ho
  · simp only [ite_eq_right ho]
    exact continuousAt_const

include g in
theorem mixed (e i : Labels (Fin L) κ ν) :
    Regular (fun v z => if z ∈ openFrame H then runMixB γ (G v) z.1 z.2 e i else 0) :=
  restrict_regular (f:=fun v z => runMixB γ (G v) z.1 z.2 e i)
    (fun v => (g.observables v).runMixB_measurable _ _) (g.mix e i)

include g in
theorem projected_mix (hg : 1 < γ) (hc : IsCutProfile H₀)
    (r : Fin (10*N) ≃ ν) (l : Fin L) (k : ν) :
    Regular (fun v z => if z ∈ openFrame H then akTarget γ (G v) H₀ r z.1 z.2 l k else 0) := by
  have hp : Continuous (fun p : ℝ × GasMatrix => clipBall p.1 p.2) := clipBall_continuous
  apply restrict_regular (f:=fun v z => akTarget γ (G v) H₀ r z.1 z.2 l k)
  · intro v
    have hm := (g.observables v).runMixB_measurable (la l) (lk k)
    exact hm.sub (hp.measurable.comp ((hm.norm.div measurable_const).prodMk
      ((g.observables v).cellCorrection_measurable hg hc (r.symm k) l)))
  · intro v
    filter_upwards [g.mix (la l) (lk k) v,g.correction v (r.symm k) l] with z hz ht
    intro ho
    exact (hz ho).sub (hp.continuousAt.comp
      (((hz ho).norm.div_const 2).prodMk_nhds ht))

end TrialData
end FamilyData

section Application

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {D : Fin L → κ → ℝ} {hN : 0 < N}

theorem TrialData.family (g : TrialData γ H V h δ G H₀ S)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (c : Calibrated γ h δ a b)
    (hD : ∀ l i, D l i = 0 ∨ D l i = 1)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (r : Fin (10*N) ≃ ν) (M : Schedule H N S J) (hN : 0 < N) :
    ∃ B, Family γ H h a b B (fun v => meshData γ (G v) H₀ r M hN D) := by
  let d := fun v => meshData γ (G v) H₀ r M hN D
  have hw (v) (z) : ((d v z).u,(d v z).w) = M.routing hN H₀ (G v).d.X z := rfl
  obtain ⟨hu,hw'⟩ := routed hN hc hf g.paths hw
  obtain ⟨C,hC⟩ := g.qbound
  refine ⟨C*C,hu,hw',?_,?_,?_,fun l i => g.mixed (la l) (ld i),
    g.projected_mix hg hc r,fun k i => g.mixed (lk k) (ld i),?_,?_⟩
  · exact fun _ _ => ⟨fun _ => measurable_const,
      fun _ => Eventually.of_forall (fun _ => continuousAt_const)⟩
  · intro k
    have he : MeasurableSet {z : ℝ × ℝ | r (localIndex hN z.2) = k} := by
      have hmem : {z : ℝ × ℝ | r (localIndex hN z.2) = k} =
          {z | (localIndex hN z.2).val = (r.symm k).val} := by
        ext z
        simp only [Set.mem_ofPred_eq,Fin.val_inj,Equiv.eq_symm_apply]
      rw [hmem]
      exact measurableSet_eq_fun (localIndex_measurable hN) measurable_const
    exact ⟨fun _ => Measurable.ite he measurable_const measurable_const,
      fun _ => Eventually.of_forall (fun _ => continuousAt_const)⟩
  · intro e
    exact ⟨fun v => ((g.observables v).meshColumns_measurable hg hc S e).comp measurable_fst,
      fun v => g.columns v e⟩
  · intro v z hz
    have hn : z ∉ openFrame H := fun he => hz ⟨he.1,he.2.mesh⟩
    simp [meshData,hn]
    exact ⟨rfl,rfl,rfl⟩
  · intro v z hz
    have h := ready (r:=r) (M:=M) (hN:=hN) (z:=z) hg hc c hD hz.1
      (g.slices v z.1 hz.1) hf
    have hh (e i) : trialQ G e (v,z) * trialQ G i (v,z) ≤ C*C := by
      have he := hC v z hz e
      have hi := hC v z hz i
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul he hi (abs_nonneg _) ((abs_nonneg _).trans he)
    exact ⟨_,_,_,h,fun l i => hh (la l) (ld i),fun l k => hh (la l) (lk k),
      fun k i => hh (lk k) (ld i)⟩

theorem TrialData.mass_map [FirstCountableTopology X] (g : TrialData γ H V h δ G H₀ S)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (c : Calibrated γ h δ a b)
    (hD : ∀ l i, D l i = 0 ∨ D l i = 1)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (r : Fin (10*N) ≃ ν) (M : Schedule H N S J) (hN : 0 < N)
    (e : Labels (Fin L) κ ν) (back : Bool) {initial : X → ℝ} (hi : Continuous initial) :
    let Q := fun v z => (meshData γ (G v) H₀ r M hN D z).book
    ∃ U : C(X,C(↥(Icc (0:ℝ) H),ℝ)), ∀ v t,
      U v t = clipped H back initial (fun u z => (Q u z).jointRate e) v t := by
  obtain ⟨_,hu⟩ := g.family hg hc c hD hf r M hN
  exact hu.clipped_update e back hi

/-- Coverage refers only to simultaneous positive densities in the physical
strip. Outside the gate there is no assumption on a solved matrix row. -/
def Covered (F : MeshRun (Fin L) κ ν N n H) (s x : ℝ) : Prop :=
  x ∈ Ioo (0:ℝ) 1 → ¬ InGate H s x →
    (∀ l i, F.a.labelDensity s x l = 0 ∨ F.d.labelDensity s x i = 0) ∧
    (∀ l u, F.a.labelDensity s x l = 0 ∨ F.k.labelDensity s x u = 0) ∧
    (∀ u i, F.k.labelDensity s x u = 0 ∨ F.d.labelDensity s x i = 0)

theorem Covered.zero (e : Covered F s x) (hx : x ∈ Ioo (0:ℝ) 1) (hn : ¬ InGate H s x) :
    Targets γ F H₀ r s x 0 0 0 := by
  obtain ⟨ad,ak,kd⟩ := e hx hn
  have hz {i j} (h : bandsQ F.a F.d F.k s i x = 0 ∨ bandsQ F.a F.d F.k s j x = 0) :
      runMixB γ F s x i j = 0 := by
    rcases h with h|h <;> simp [runMixB,mixB,h]
  constructor
  · exact fun l i => (hz (i:=la l) (j:=ld i) (ad l i)).symm
  · exact fun u i => (hz (i:=lk u) (j:=ld i) (kd u i)).symm
  · intro u l
    have hh := hz (i:=la l) (j:=lk (r u)) (ak l (r u))
    change (0:GasMatrix) = _ - clipBall (‖runMixB γ F s x (la l) (lk (r u))‖/2) _
    rw [hh]
    simp [clipBall]

theorem TrialData.fixed_rows (g : TrialData γ H V h δ G H₀ S) (v : X)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (c : Calibrated γ h δ a b)
    (hD : ∀ l i, D l i = 0 ∨ D l i = 1)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (hcover : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x, Covered (G v) s x)
    (hP : ∀ z : ℝ × ℝ, ((G v).P z.1 z.2).rate =
      (meshData γ (G v) H₀ r M hN D z).book.jointRate) :
    let F := G v
    (∀ l, Measurable (fun z : ℝ × ℝ => (F.P z.1 z.2).rate l)) ∧
    ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x,
    ∃ Q : JointBook (Fin L) κ ν, ∃ Tad Tak Tkd,
      (F.P s x).rate = Q.jointRate ∧
      MatrixRows Q h b
        (F.a.labelDensity s x) (F.d.labelDensity s x) (F.k.labelDensity s x)
        (meshColumns γ F H₀ S s) Tad Tak Tkd ∧
      (Q.u,Q.w) = M.routing hN H₀ F.d.X (s,x) ∧
      Mask H s x Q r Tad ∧
      (InGate H s x ∨ x ∈ Ioo (0:ℝ) 1 → Targets γ F H₀ r s x Tad Tak Tkd) := by
  obtain ⟨_,hu⟩ := g.family hg hc c hD hf r M hN
  constructor
  · intro l
    convert (hu.rates l).meas v using 1
    funext z
    exact congrFun (hP z) l
  · have hm : ∀ᵐ s ∂volume.restrict (Icc 0 H), s ∈ Ioo 0 H := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hcover,hm] with s hs ht
    filter_upwards [hs] with x hx
    obtain ⟨hr,hw,hm,htg⟩ := solved (r:=r) (hN:=hN) (M:=M) (z:=(s,x))
      hg hc c hD (Ioo_subset_Ico_self ht) (g.slices v s (Ioo_subset_Ico_self ht)) hf
    refine ⟨_,_,_,_,hP (s,x),hr,hw,hm,?_⟩
    intro h
    by_cases hh : InGate H s x
    · exact htg hh
    · have hn : (s,x) ∉ openFrame H := fun he => hh he.2
      simp only [meshData,ite_eq_right hn]
      exact (hx.zero (γ:=γ) (H₀:=H₀) (r:=r) (h.resolve_left hh) hh)

end Application

section Fixed

def trialMass (F : MeshRun (Fin L) κ ν N n H) : Labels (Fin L) κ ν → ℝ → ℝ :=
  Sum.elim (Sum.elim F.a.m F.d.m) F.k.m

def backward (J : Finset (Fin L)) : Labels (Fin L) κ ν → Bool :=
  Sum.elim (Sum.elim (fun l => decide (l ∈ J)) (fun _ => false)) (fun _ => false)

/-- A representative of the computed rate field and the fixed-point
equation for the single continuous clipped update. No matrix solve, mass
integrability or rate measurability is postulated here. -/
structure Fixed (γ V : ℝ) (F : MeshRun (Fin L) κ ν N n H)
    (H₀ φ : ℝ → ℝ) (r : Fin (10*N) ≃ ν) (S : Finset κ)
    (y : ν → ℝ) (J : Finset (Fin L)) (M : Schedule H N S J) (D : Fin L → κ → ℝ) : Prop where
  motion : BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R
  plan : Shapes F.a F.d F.k y φ (meshWidth 0 N)
  ordered : Monotone (fun i => F.a.X i 0)
  initial : bandsMass F.a F.d F.k 0 ≤ V
  generators : MeshGenerators γ F H₀ S
  continuous : ContinuousOn (Function.uncurry F.U) (Icc 0 H ×ˢ Icc (0:ℝ) 1)
  signs : ∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0
  starts : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → meshWidth 0 N < |F.d.X i 0 - F.d.X j 0|
  path : PathUpdates γ F M
  waves : WaveMotion γ F H₀
  fine : meshWidth 0 N ≤ routeResolution H (Fintype.card S)
  mesh : 0 < N
  targets : Nonempty (↥(Jᶜ) ≃ S × Fin (10*N))
  zero : ∀ i ∉ S, F.d.m i 0 = 0
  velocity : ∀ i ∉ S, ∀ᵐ t ∂volume.restrict (Icc (M.d.time i) H),
    F.v t (ld i) = -acousticC γ (log (pressure γ (F.U t (F.d.X i t))))
      (entropy γ (F.U t (F.d.X i t)))
  flag : ∀ l i, D l i = 0 ∨ D l i = 1
  cover : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x, Covered F s x
  representative : ∀ z : ℝ × ℝ, (F.P z.1 z.2).rate =
    (meshData γ F H₀ r M mesh D z).book.jointRate
  mass : ∀ e, ∀ t ∈ Icc 0 H, trialMass F e t =
    clipped H (backward J e) (fun _ : Unit => trialMass F e 0)
      (fun _ z => (meshData γ F H₀ r M mesh D z).book.jointRate e) () t

variable {D : Fin L → κ → ℝ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H}

theorem TrialData.update (v : X)
    (g : TrialData γ H V (stateMatrix γ (reference γ) 0 0) δ G H₀ S)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (c : Calibrated γ (stateMatrix γ (reference γ) 0 0) δ a b)
    {W : ℝ} (u : Fixed γ W (G v) H₀ φ r S y J M D) :
    UpdateRun γ W b (G v) H₀ φ r S y J M := by
  have hf : meshWidth 0 N ≤ launchResolution (Fintype.card S) := u.fine.trans (min_le_left _ _)
  obtain ⟨hm,hr⟩ := g.fixed_rows v hg hc c u.flag hf u.cover u.representative
  obtain ⟨_,family⟩ := g.family hg hc c u.flag hf r M u.mesh
  have hrep (s x : ℝ) : ((G v).P s x).rate =
      (meshData γ (G v) H₀ r M u.mesh D (s,x)).book.jointRate :=
    u.representative (s,x)
  have hi (e : Labels (Fin L) κ ν) :
      IntegrableOn (spaceRate (G v).P e) (Icc 0 H) := by
    obtain ⟨_,hp⟩ := (family.rates e).packet
    have h := hp.dom.mono' (hp.meas v).aestronglyMeasurable
      (by simpa using hp.bound v)
    unfold spaceRate
    simp_rw [hrep]
    exact h.integral_prod_left.integrableOn
  have heq (e : Labels (Fin L) κ ν) (t : ℝ) (ht : t ∈ Icc 0 H) :
      trialMass (G v) e t =
      max (if backward J e then -(∫ s in Icc t H, spaceRate (G v).P e s)
        else trialMass (G v) e 0 + ∫ s in Icc 0 t, spaceRate (G v).P e s) 0 := by
    unfold spaceRate
    simp_rw [hrep]
    exact u.mass e t ht
  refine ⟨u.motion,u.plan,u.ordered,hm,g.observables v,⟨fun i => hi (ld i),?_⟩,
    ⟨fun k => hi (lk k),?_⟩,u.initial,u.generators,u.continuous,u.signs,u.starts,
    u.path,u.waves,u.fine,u.mesh,u.targets,u.zero,u.velocity,hr,?_,?_⟩
  · exact fun i t ht => heq (ld i) t ht
  · exact fun k t ht => heq (lk k) t ht
  · intro l hl t ht
    rw [intervalIntegral.integral_of_le ht.2,← integral_Icc_eq_integral_Ioc]
    simpa [backward,la,trialMass,hl] using heq (la l) t ht
  · intro l hl t ht
    rw [TrialBand.signedMass,intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc]
    simpa [backward,la,trialMass,hl] using heq (la l) t ht

end Fixed

section Representation

private theorem empty_kd {ι : Type} [Fintype ι] (Q : JointBook ι κ ν) (j : ι)
    (hk : Q.kd = 0) : (Q.register j).rate = Q.jointRate := by
  funext e
  rcases e with (l|i)|r
  · change (Q.register j).rate (la l) = Q.jointRate (la l)
    rw [CrossingBook.rate_a,JointBook.left]
    simp [CrossingBook.gain,CrossingBook.charge,JointBook.register,JointBook.gain,
      JointBook.amount,hk]
  · change (Q.register j).rate (ld i) = Q.jointRate (ld i)
    rw [CrossingBook.rate_d,JointBook.right]
    simp [CrossingBook.birth,CrossingBook.input,JointBook.register,JointBook.input,
      JointBook.birth,JointBook.amount,hk]
  · change (Q.register j).rate (lk r) = Q.jointRate (lk r)
    rw [CrossingBook.rate_k,JointBook.stationary]
    rfl

/-- The bookkeeping field in TrialRun can store these rates. Its payer
index is an arbitrary storage index, never an additional routing choice. -/
theorem representative_exists (hc : IsCutProfile H₀) (hh : 0 < H)
    (hN : 0 < N) (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (D : Fin L → κ → ℝ) (r : Fin (10*N) ≃ ν) (M : Schedule H N S J) :
    ∃ P : ℝ → ℝ → CrossingBook (Fin L) κ ν, ∀ z : ℝ × ℝ, (P z.1 z.2).rate =
      (meshData γ F H₀ r M hN D z).book.jointRate := by
  let Q := fun z => (meshData γ F H₀ r M hN D z).book
  obtain ⟨j₀,_⟩ := launchTime_step (mesh_width_pos 0 hN)
    (show (0:ℝ) ∈ Ico 0 H from ⟨le_rfl,hh⟩)
  let l := (M.a (j₀,⟨0,by omega⟩)).val
  refine ⟨fun s x => (Q (s,x)).register l,?_⟩
  intro z
  by_cases hs : z.1 ∈ Ico 0 H
  · obtain ⟨j,hj⟩ := launchTime_step (mesh_width_pos 0 hN) hs
    have hw : ((Q z).u,(Q z).w) = M.routing hN H₀ F.d.X z := rfl
    rw [M.routing_step hN H₀ F.d.X hs hj] at hw
    exact JointBook.register_rate (M.pairedAt hc hf hj hw).full.1 l
  · have hn : z ∉ openFrame H := fun he => hs he.1
    apply empty_kd
    ext r i
    simp [Q,meshData,Data.book,Data.kd,Row.flow,force,hn]

end Representation

section APosteriori

variable {D : Fin L → κ → ℝ}

private theorem density_on_box {ι : Type} {j : SpeedBand} (a : TrialBand ι j H)
    (i : ι) :
    ContinuousOn (fun p : Unit × ℝ × ℝ => a.labelDensity p.2.1 p.2.2 i)
      (univ ×ˢ (Icc (0:ℝ) H ×ˢ Icc (-1/8:ℝ) (9/8))) := by
  have ht : MapsTo (fun p : Unit × ℝ × ℝ => p.2.1)
      (univ ×ˢ (Icc (0:ℝ) H ×ˢ Icc (-1/8:ℝ) (9/8))) (Icc 0 H) := fun _ h => h.2.1
  exact ((a.cont i).comp continuous_snd.fst.continuousOn ht).mul
    ((a.shape i).comp_continuousOn (continuous_snd.snd.continuousOn.sub
      ((a.lip i).continuousOn.comp continuous_snd.fst.continuousOn ht)))

/-- For a posteriori estimates on an already fixed run, only the single
trial is needed. This specialization makes no existence claim and is
independent of the parameter-continuity theorem for a whole family. -/
theorem Fixed.update (u : Fixed γ V F H₀ φ r S y J M D)
    (hg : 1 < γ) (hh : 0 ≤ H) (hc : IsCutProfile H₀)
    (c : Calibrated γ (stateMatrix γ (reference γ) 0 0) δ a b)
    (ho : F.Observables γ) {W : ℝ} (hW : 0 < W)
    (hu : UniformColumns γ H W (reference γ)) (hd : 2*W ≤ δ)
    (hb : bandsMass F.a F.d F.k H ≤ 2*W)
    (ha : ∀ s ∈ Ico 0 H, ∀ l, F.v s (la l) ∈ Icc (1/2:ℝ) (3/2))
    (hi : ∀ s ∈ Ico 0 H, ∀ i, F.v s (ld i) ∈ Icc (-3/2:ℝ) (-1/2)) :
    UpdateRun γ V b F H₀ φ r S y J M := by
  have he := right_mem_Icc.mpr hh
  have hs := hu he (u.motion.preliminary he hW hb)
  refine TrialData.update (V:=W) (G:=fun _ : Unit => F) () ?_ hg hc c u
  refine ⟨fun _ => ho,?_,continuous_const,?_,fun _ => Eventually.of_forall fun _ => continuousAt_const,
    fun _ _ => Eventually.of_forall fun _ => continuousAt_const,
    fun _ _ => Eventually.of_forall fun _ => continuousAt_const,
    fun _ _ => Eventually.of_forall fun _ => continuousAt_const,
    fun _ _ _ => Eventually.of_forall fun _ => continuousAt_const⟩
  · intro _ s h
    have ht := Ico_subset_Icc_self h
    have hm := (bandsMass_mono F.a F.d F.k ht he ht.2).trans hb
    obtain ⟨hla,hld⟩ := u.motion.fields ht hm
    exact ⟨(hs s ht).1,(hs s ht).2,hm,
      fun l => ⟨by rw [abs_of_nonneg (hla l).1]; exact (hla l).2.trans hd,
        (u.motion.left s ht l).2⟩,
      fun i => ⟨by rw [abs_of_nonneg (hld i).1]; exact (hld i).2.trans hd,
        (u.motion.right s ht i).2⟩,
      u.motion.fixed s ht,ha s h,hi s h⟩
  · rintro ((l|i)|k)
    · exact density_on_box F.a l
    · exact density_on_box F.d i
    · exact density_on_box F.k k

end APosteriori

theorem estimates_of_fixed {C : ℝ}
    (hg : 1 < γ) (hh : 0 < H) (hc : IsCutProfile H₀)
    (hC : 0 < C) :
    ∃ ρ δ A M K a : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < A ∧ 0 < M ∧ 0 < K ∧ 0 < a ∧
      ∀ V ∈ Ioc (0:ℝ) δ, ∃ D : Test → ℝ,
      ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {N k n d : ℕ}
        {F : MeshRun (Fin d) κ ν k n H} {r : Fin (10*k) ≃ ν}
        {S : Finset κ} {y : ν → ℝ} {J : Finset (Fin d)} {B : Schedule H k S J}
        {φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {W : Fin (10*k) → ℝ}
        {b σ h c G : ℝ} {E : Fin d → κ → ℝ},
      σ*b^3 ≤ 1 → Fixed γ V F H₀ φ r S y J B E →
      F.Observables γ → bandsMass F.a F.d F.k H ≤ ρ →
      (∀ s ∈ Ico 0 H, ∀ l, F.v s (la l) ∈ Icc (1/2:ℝ) (3/2)) →
      (∀ s ∈ Ico 0 H, ∀ i, F.v s (ld i) ∈ Icc (-3/2:ℝ) (-1/2)) →
      AssignedGrid γ F H₀ φ r y N z P W b σ C K a h c G →
      (∀ t ∈ Icc 0 H, Near 1 (reference γ) (A*V) (F.U t)) ∧
      EntropyBudget γ 1 H (reference γ) (A*V^3) F.U ∧
      TrialEstimate γ H (M*V) (reverseError (meshWidth 0 k) N 0) D F.U := by
  obtain ⟨ε,c₀,T,cal⟩ := calibration hg
    (show 0 < stateMatrix γ (reference γ) 0 0 from Real.exp_pos _)
  obtain ⟨η,hη,hu⟩ := uniform_columns hg (show reference γ 1 = 0 from rfl) hh.le
  let W := min η (ε/2)
  have hε := cal.2.1
  have hW : 0 < W := by unfold W; positivity
  have hT := cal.2.2.2.1
  obtain ⟨δ,A,M,K,a,hδ,hA,hM,hK,ha,hr⟩ := estimates_of_updates hT hg hh hc hC
  refine ⟨2*W,δ,A,M,K,a,by positivity,hδ,hA,hM,hK,ha,?_⟩
  intro V hV
  obtain ⟨D,hD⟩ := hr V hV
  refine ⟨D,?_⟩
  intro κ ν _ _ N k n d F r S y J B φ z P W' b σ h c G E hscale u ho hb hv hi e
  have hw : UniformColumns γ H W (reference γ) := hu W ⟨hW.le,min_le_left _ _⟩
  have hd : 2*W ≤ ε := by linarith [show W ≤ ε/2 from min_le_right _ _]
  exact hD hscale (u.update hg hh.le hc cal ho hW hw hd hb hv hi) e

end RateMap
end Glass.Reverse12.Weighted
