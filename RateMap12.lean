import TableMap12
import Paper.Sections.RowLipschitz

/-! The finite-dimensional solve in (7.11). Convex combinations of
columns are taken before the two scalar coordinates are solved. -/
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

variable {a b σ D q p' u z : ℝ} {A O I C R U : GasMatrix} {Z : ℝ → GasMatrix}

/-- The two free entries and a fixed first generator coordinate. -/
def LinearColumn (γ r : ℝ) (A : GasMatrix) : Prop :=
  A = gasGenerator γ r (A 2 2) (A 0 1)

structure CloseColumn (γ h r s t : ℝ) (A : GasMatrix) : Prop where
  form : LinearColumn γ r A
  bound : ‖A - gasGenerator γ r s (h*t)‖ ≤ min (h/16) (1/4)

theorem controlled {r s t l v : ℝ} (hg : 1 < γ) (hc : ColumnControl γ V h Z)
    (ha : MassColumn γ V Z r s t l v A) : CloseColumn γ h r s t A := by
  obtain ⟨hn,he,_,ht⟩ := hc ha
  unfold columnQ at he
  have hd := (div_eq_iff (alpha_bounds hg).1.ne').mp he
  refine ⟨?_,hn⟩
  unfold LinearColumn
  conv => lhs; rw [ht]
  unfold gasGenerator
  congr 1
  linarith

theorem average {ι : Type} [Fintype ι] {w : ι → ℝ} {U : ι → GasMatrix} {r s t : ℝ}
    (hw : FullSplit w) (ha : ∀ i, CloseColumn γ h r s t (U i)) :
    CloseColumn γ h r s t (∑ i, w i • U i) := by
  let X := ∑ i, w i • U i
  let ref := gasGenerator γ r s (h*t)
  have avg (a b : Fin 3) : X a b = ∑ i, w i * U i a b := by
    simp [X,Matrix.sum_apply]
  have hz (a b : Fin 3) (hx : ∀ x y v, triLie x y v a b = 0) : X a b = 0 := by
    rw [avg a b]
    apply Finset.sum_eq_zero
    intro i _
    rw [(ha i).form]
    simp [gasGenerator,hx]
  constructor
  · change X = gasGenerator γ r (X 2 2) (X 0 1)
    have h0 : X 0 0 = alpha γ*r + beta γ * X 2 2 := by
      rw [avg 0 0,avg 2 2]
      have e (i) : U i 0 0 = alpha γ*r + beta γ * U i 2 2 :=
        congrArg (fun M : GasMatrix => M 0 0) (ha i).form
      simp_rw [e,mul_add]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,hw.2,one_mul,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    ext a b
    fin_cases a <;> fin_cases b <;> simp [gasGenerator,triLie,h0]
    all_goals exact hz _ _ (fun _ _ _ => rfl)
  · have he : ∑ i, w i • (U i - ref) = X - ref := by
      simp only [X,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hw.2,one_smul]
    change ‖X-ref‖ ≤ _
    rw [← he]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, w i * min (h/16) (1/4) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul,Real.norm_of_nonneg (hw.1 i)]
        exact mul_le_mul_of_nonneg_left (ha i).bound (hw.1 i)
      _ = _ := by rw [← Finset.sum_mul,hw.2,one_mul]

structure Geometry (γ h D : ℝ) (A O I C : GasMatrix) : Prop where
  positive : 0 < h
  flag : D = 0 ∨ D = 1
  plus : CloseColumn γ h 1 0 (-1) A
  out : CloseColumn γ h (-1) 0 (-1) O
  input : CloseColumn γ h (-1) 0 (-1) I
  stationary : CloseColumn γ h 0 (-1) 0 C

theorem Geometry.near (g : Geometry γ h D A O I C) :
    NearCrossing h (rowColumn D A O I 0 1) (C 0 1) (rowColumn D A O I 2 2) (C 2 2) :=
  row_near g.positive le_rfl g.flag (by simpa using g.plus.bound)
    (by simpa using g.out.bound) (by simpa using g.input.bound) (by simpa using g.stationary.bound)

theorem combination (hA : LinearColumn γ 1 A)
    (hO : LinearColumn γ (-1) O) (hI : LinearColumn γ (-1) I) (D : ℝ) :
    LinearColumn γ 0 (rowColumn D A O I) := by
  unfold LinearColumn at *
  rw [hA,hO,hI]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gasGenerator,triLie,rowColumn]; ring

theorem equation {f y : ℝ} (hA : LinearColumn γ 0 A) (hC : LinearColumn γ 0 C)
    (hR : LinearColumn γ 0 R) :
    f • A + y • C = R ↔ crossingEq (A 0 1) (C 0 1) (A 2 2) (C 2 2) (R 0 1) (R 2 2) f y := by
  constructor
  · intro he
    rw [← he]
    simp [crossingEq,mul_comm]
  · intro he
    unfold LinearColumn at *
    rw [hA,hC,hR]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gasGenerator,triLie]
    · linear_combination beta γ * he.2
    · linear_combination he.1
    · linear_combination he.2

/-- A disabled transaction has zero target. An enabled one has the
signed pure translation from the bracket, up to the projected correction. -/
def Load (γ a b σ q p : ℝ) (R : GasMatrix) : Prop :=
  R = 0 ∨ ∃ z u v : ℝ, z ∈ Icc (a*q*p) (b*q*p) ∧
    |u| ≤ z/2 ∧ |v| ≤ z/2 ∧ R = gasGenerator γ 0 v (-σ*z+u)

theorem bracket (hz : z ∈ Icc (a*q*p') (b*q*p')) (h₀ : 0 ≤ z)
    (hr : R = triLie 0 (-σ*z) 0) : Load γ a b σ q p' R := by
  have hb : |(0:ℝ)| ≤ z/2 := by rw [abs_zero]; positivity
  exact Or.inr ⟨z,0,0,hz,hb,hb,by simp [hr,gasGenerator]⟩

theorem projected (hz : z ∈ Icc (a*q*p') (b*q*p')) (h₀ : 0 ≤ z)
    (hr : R = triLie 0 (-σ*z) 0) (hu : LinearColumn γ 0 U) (ht : t ≤ z/2) :
    Load γ a b σ q p' (R - clipBall t U) := by
  let P := clipBall t U
  have hp : ‖P‖ ≤ z/2 := by
    unfold P
    rw [clipBall_norm]
    exact (min_le_left _ _).trans (max_le ht (by positivity))
  refine Or.inr ⟨z,-P 0 1,-P 2 2,hz,?_,?_,?_⟩
  · rw [abs_neg]
    exact (gasMatrix_entry_le P 0 1).trans hp
  · rw [abs_neg]
    exact (gasMatrix_entry_le P 2 2).trans hp
  have hP : P = gasGenerator γ 0 (P 2 2) (P 0 1) := cut_coordinate_clip _ hu
  change R-P = _
  conv => lhs; rw [hr,hP]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triLie,gasGenerator,sub_eq_add_neg]

def force (A C R : GasMatrix) :=
  (C 2 2*R 0 1 - C 0 1*R 2 2)/(A 0 1*C 2 2 - C 0 1*A 2 2)

def entropyRate (A C R : GasMatrix) :=
  (A 0 1*R 2 2 - A 2 2*R 0 1)/(A 0 1*C 2 2 - C 0 1*A 2 2)

/-- Solve the entire matrix equation with the explicit Cramer coefficients.
The same computation also returns zero for a switched-off row. -/
theorem solve (g : Geometry γ h D A O I C)
    (hs : σ = 1 ∨ σ = -1) (ha : 0 < a) (hb : 0 < b)
    (hq : 0 ≤ q) (hp : 0 ≤ p') (hr : Load γ a b σ q p' R) :
    SolvedEntry h b σ q p' D (force (rowColumn D A O I) C R)
      (entropyRate (rowColumn D A O I) C R) A O I C R := by
  rcases hr with rfl|⟨z,u,v,hz,hu,hv,rfl⟩
  · left
    simp [force,entropyRate]
  rw [mul_assoc,mul_assoc b] at hz
  let P := rowColumn D A O I
  let T := gasGenerator γ 0 v (-σ*z+u)
  have he (f y : ℝ) : f • P + y • C = T ↔
      crossingEq (P 0 1) (C 0 1) (P 2 2) (C 2 2) (-σ*z+u) v f y :=
    equation (combination g.plus.form g.out.form g.input.form D) g.stationary.form
      (show LinearColumn γ 0 T from rfl)
  obtain ⟨f,y,hsol,hunique,_,_,hf,hf',hy⟩ :=
    g.near.solve_signed hs ha hb hq hp hz.1 hz.2 hu hv
  have hfor : f = force P C T := (g.near.formula hsol).1
  have hent : y = entropyRate P C T := (g.near.formula hsol).2
  change SolvedEntry h b σ q p' D (force P C T) (entropyRate P C T) A O I C T
  rw [← hfor,← hent]
  refine Or.inr ⟨a,ha,⟨f,y,(he f y).mpr hsol,
    fun F Y H => hunique F Y ((he F Y).mp H),hf,hf',hy,?_⟩,(he f y).mpr hsol⟩
  intro ι inst l o i k hl ho hi hk
  refine ⟨l,o,i,k,D,_,_,_,_,f,y,z,u,v,hl,ho,hi,hk,g.flag,g.near,
    le_trans (by positivity) hz.1,hz.2,hu,hv,?_,rfl⟩
  rcases hs with rfl|rfl
  · exact Or.inl (by simpa using hsol)
  · exact Or.inr (by simpa using hsol)

theorem estimate {f y : ℝ}
    (he : SolvedEntry h b σ q p' D f y A O I C R)
    (hs : σ = 1 ∨ σ = -1) (hq : 0 ≤ q) (hp : 0 ≤ p') :
    |f| ≤ 2*b/h*q*p' ∧ |y| ≤ 18*h*|f| ∨ f = 0 ∧ y = 0 := by
  rcases he with ⟨rfl,rfl,_⟩|⟨_,ha,hr,hf⟩
  · exact Or.inr ⟨rfl,rfl⟩
  exact Or.inl (hr.coefficients hf hr.h_pos ha hq hp hs).2

section Regularity

variable {X : Type} [TopologicalSpace X]

/-- Exceptional sets may depend on the trial, as happens for moving cuts. -/
structure Regular {E : Type} [MeasurableSpace E] [TopologicalSpace E]
    (f : X → ℝ × ℝ → E) : Prop where
  meas : ∀ u, Measurable (f u)
  cont : ∀ u, ∀ᵐ z ∂plane, ContinuousAt (fun v => f v z) u

variable {f g : X → ℝ × ℝ → ℝ} {P Q Y D' : X → ℝ × ℝ → GasMatrix}

theorem Regular.elem (h : Regular P) (i j : Fin 3) :
    Regular (fun u z => P u z i j) := by
  have he : Continuous (fun M : GasMatrix => M i j) := continuous_id.matrix_elem _ _
  exact ⟨fun u => he.measurable.comp (h.meas u),
    fun u => (h.cont u).mono fun _ hh => he.continuousAt.comp hh⟩

theorem Regular.mul (hf : Regular f) (hg : Regular g) :
    Regular (fun u z => f u z*g u z) :=
  ⟨fun u => (hf.meas u).mul (hg.meas u),
    fun u => ((hf.cont u).and (hg.cont u)).mono fun _ h => h.1.mul h.2⟩

theorem Regular.sub (hf : Regular f) (hg : Regular g) :
    Regular (fun u z => f u z-g u z) :=
  ⟨fun u => (hf.meas u).sub (hg.meas u),
    fun u => ((hf.cont u).and (hg.cont u)).mono fun _ h => h.1.sub h.2⟩

theorem Regular.row (hD : Regular f) (ha : Regular P) (ho : Regular Q) (hi : Regular Y) :
    Regular (fun u z => rowColumn (f u z) (P u z) (Q u z) (Y u z)) := by
  constructor
  · intro u
    exact ((ha.meas u).add ((measurable_const.add (hD.meas u)).smul
      (ho.meas u))).sub ((hD.meas u).smul (hi.meas u))
  · intro u
    filter_upwards [hD.cont u,ha.cont u,ho.cont u,hi.cont u] with z hd ha ho hi
    exact (ha.add ((continuousAt_const.add hd).smul ho)).sub (hd.smul hi)

theorem Regular.projection (hp : Regular P) (hq : Regular Q) (ht : Regular f) :
    Regular (fun u z => P u z - clipBall (f u z) (Q u z)) := by
  have hc : Continuous (fun v : ℝ × GasMatrix => clipBall v.1 v.2) := clipBall_continuous
  constructor
  · intro u
    exact (hp.meas u).sub (hc.measurable.comp ((ht.meas u).prodMk (hq.meas u)))
  · intro u
    filter_upwards [hp.cont u,hq.cont u,ht.cont u] with z ha hb ht
    exact ha.sub (hc.continuousAt.comp (ht.prodMk_nhds hb))

def frame (H : ℝ) : Set (ℝ × ℝ) := Ico (0:ℝ) H ×ˢ Icc (-1/8:ℝ) (9/8)

theorem Regular.quotient (hf : Regular f) (hg : Regular g)
    (hn : ∀ u z, z ∈ frame H → g u z ≠ 0)
    (hz : ∀ u z, z ∉ frame H → f u z = 0) :
    Regular (fun u z => f u z/g u z) := by
  refine ⟨fun u => (hf.meas u).div (hg.meas u),?_⟩
  intro u
  filter_upwards [hf.cont u,hg.cont u] with z ha hb
  by_cases he : z ∈ frame H
  · exact ha.div hb (hn u z he)
  · simp only [fun v => hz v z he,zero_div]
    exact continuousAt_const

theorem Regular.coeffs (ha : Regular P) (hc : Regular Q) (hr : Regular Y)
    (hn : ∀ u z, z ∈ frame H →
      NearCrossing h (P u z 0 1) (Q u z 0 1) (P u z 2 2) (Q u z 2 2))
    (hz : ∀ u z, z ∉ frame H → Y u z = 0) :
    Regular (fun u z => force (P u z) (Q u z) (Y u z)) ∧
    Regular (fun u z => entropyRate (P u z) (Q u z) (Y u z)) := by
  have hd := ((ha.elem 0 1).mul (hc.elem 2 2)).sub ((hc.elem 0 1).mul (ha.elem 2 2))
  have h₁ := ((hc.elem 2 2).mul (hr.elem 0 1)).sub ((hc.elem 0 1).mul (hr.elem 2 2))
  have h₂ := ((ha.elem 0 1).mul (hr.elem 2 2)).sub ((ha.elem 2 2).mul (hr.elem 0 1))
  have hne (u) (z) (he : z ∈ frame H) := ((hn u z he).pos.trans_le (hn u z he).det.1).ne'
  exact ⟨h₁.quotient hd hne (by intro u z he; simp [hz u z he]),
    h₂.quotient hd hne (by intro u z he; simp [hz u z he])⟩

def envelope (H c : ℝ) := (frame H).indicator (fun _ => c)

theorem Regular.packet (hf : Regular f)
    (hb : ∀ u z, z ∈ frame H → |f u z| ≤ B)
    (hz : ∀ u z, z ∉ frame H → f u z = 0) :
    Packet f (envelope H B) := by
  refine ⟨hf.meas,fun u => Eventually.of_forall (fun z => ?_),?_,hf.cont⟩
  · by_cases he : z ∈ frame H
    · simpa [envelope,he] using hb u z he
    · simp [envelope,he,hz u z he]
  · have hi : IntegrableOn (fun _ => B) (frame H) plane := by
      refine integrableOn_const ?_
      unfold frame plane
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp) (by simp)
    exact hi.integrable_indicator (measurableSet_Ico.prod measurableSet_Icc)

end Regularity

section Kernel

variable {X : Type} [TopologicalSpace X] {f g : X → ℝ × ℝ → ℝ}

/-- A uniform bound with finite support. No integrable majorant or integrated
continuity is assumed in the input to the local solver. -/
structure Kernel (H : ℝ) (f : X → ℝ × ℝ → ℝ) : Prop extends Regular f where
  bounded : ∃ c : ℝ, ∀ u z, z ∈ frame H → |f u z| ≤ c
  off : ∀ u z, z ∉ frame H → f u z = 0

theorem Kernel.packet (hf : Kernel H f) : ∃ c, Packet f (envelope H c) := by
  obtain ⟨c,hc⟩ := hf.bounded
  exact ⟨c,hf.toRegular.packet hc hf.off⟩

theorem Kernel.add (hf : Kernel H f) (hg : Kernel H g) :
    Kernel H (fun u z => f u z + g u z) := by
  obtain ⟨c,hc⟩ := hf.bounded
  obtain ⟨d,hd⟩ := hg.bounded
  exact ⟨⟨fun u => (hf.meas u).add (hg.meas u),
    fun u => ((hf.cont u).and (hg.cont u)).mono fun _ h => h.1.add h.2⟩,
    ⟨c+d,fun u z hz => (abs_add_le _ _).trans (add_le_add (hc u z hz) (hd u z hz))⟩,
    fun u z hz => by rw [hf.off u z hz,hg.off u z hz,add_zero]⟩

theorem Kernel.neg (hf : Kernel H f) : Kernel H (fun u z => -f u z) := by
  obtain ⟨c,hc⟩ := hf.bounded
  exact ⟨⟨fun u => (hf.meas u).neg,fun u => (hf.cont u).mono fun _ h => h.neg⟩,
    ⟨c,fun u z hz => by simpa using hc u z hz⟩,fun u z hz => by simp [hf.off u z hz]⟩

theorem Kernel.weight (hf : Kernel H f) (hg : Regular g)
    (hb : ∀ u z, z ∈ frame H → |g u z| ≤ B) :
    Kernel H (fun u z => g u z * f u z) := by
  obtain ⟨c,hc⟩ := hf.bounded
  refine ⟨hg.mul hf.toRegular,⟨|B| * |c|,?_⟩,fun u z hz => by simp [hf.off u z hz]⟩
  intro u z hz
  rw [abs_mul]
  exact mul_le_mul ((hb u z hz).trans (le_abs_self _)) ((hc u z hz).trans (le_abs_self _))
    (abs_nonneg _) (abs_nonneg _)

theorem Kernel.sum {ι : Type} [Fintype ι] {F : ι → X → ℝ × ℝ → ℝ}
    (hf : ∀ i, Kernel H (F i)) : Kernel H (fun u z => ∑ i, F i u z) := by
  choose c hc using fun i => (hf i).bounded
  refine ⟨⟨fun u => Finset.measurable_fun_sum _ fun i _ => (hf i).meas u,?_⟩,
    ⟨∑ i, c i,fun u z hz => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hc i u z hz)⟩,
    fun u z hz => Finset.sum_eq_zero fun i _ => (hf i).off u z hz⟩
  intro u
  filter_upwards [ae_all_iff.mpr (fun i => (hf i).cont u)] with z hz
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro i _
  exact hz i

structure Row where
  flag : ℝ
  plus : GasMatrix
  out : GasMatrix
  input : GasMatrix
  k : GasMatrix
  target : GasMatrix

namespace Row

def first (r : Row) := rowColumn r.flag r.plus r.out r.input
def flow (r : Row) := force r.first r.k r.target
def contact (r : Row) := entropyRate r.first r.k r.target

structure Valid (γ h a b σ q p : ℝ) (r : Row) : Prop where
  geo : Geometry γ h r.flag r.plus r.out r.input r.k
  sign : σ = 1 ∨ σ = -1
  lower : 0 < a
  upper : 0 < b
  pos : 0 ≤ q
  pos' : 0 ≤ p
  load : Load γ a b σ q p r.target

theorem Valid.solved {r : Row} (hr : r.Valid γ h a b σ q p') :
    SolvedEntry h b σ q p' r.flag r.flow r.contact r.plus r.out r.input r.k r.target :=
  solve hr.geo hr.sign hr.lower hr.upper hr.pos hr.pos' hr.load

theorem Valid.bounds {r : Row} (hr : r.Valid γ h a b σ q p') :
    |r.flow| ≤ 2*b/h*q*p' ∧ |r.contact| ≤ 18*h*|r.flow| := by
  rcases estimate hr.solved hr.sign hr.pos hr.pos' with h|⟨hf,hy⟩
  · exact h
  have := hr.upper
  have := hr.pos
  have := hr.pos'
  have := hr.geo.positive
  rw [hf,hy,abs_zero,mul_zero]
  exact ⟨by positivity,le_rfl⟩

structure Inputs (r : X → ℝ × ℝ → Row) : Prop where
  flag : Regular (fun u z => (r u z).flag)
  plus : Regular (fun u z => (r u z).plus)
  out : Regular (fun u z => (r u z).out)
  input : Regular (fun u z => (r u z).input)
  k : Regular (fun u z => (r u z).k)
  target : Regular (fun u z => (r u z).target)

theorem kernels {r : X → ℝ × ℝ → Row}
    (hi : Inputs r) (ho : ∀ u z, z ∉ frame H → (r u z).target = 0)
    (hv : ∀ u z, z ∈ frame H → ∃ q p, (r u z).Valid γ h a b σ q p ∧ q*p ≤ B) :
    Kernel H (fun u z => (r u z).flow) ∧ Kernel H (fun u z => (r u z).contact) := by
  have hn (u) (z) (he : z ∈ frame H) :
      NearCrossing h ((r u z).first 0 1) ((r u z).k 0 1)
        ((r u z).first 2 2) ((r u z).k 2 2) := by
    obtain ⟨_,_,hv,_⟩ := hv u z he
    exact hv.geo.near
  obtain ⟨hf,hy⟩ := (hi.flag.row hi.plus hi.out hi.input).coeffs hi.k hi.target hn ho
  have hb (u) (z) (he : z ∈ frame H) :
      |(r u z).flow| ≤ 2*b/h*B ∧ |(r u z).contact| ≤ 18*h*(2*b/h*B) := by
    obtain ⟨q,p,hv,hqp⟩ := hv u z he
    have := hv.geo.positive
    have := hv.upper
    have h₁ := hv.bounds.1
    rw [mul_assoc (2*b/h)] at h₁
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hqp (by positivity))
    exact ⟨h₂,hv.bounds.2.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))⟩
  exact ⟨⟨hf,⟨_,fun u z he => (hb u z he).1⟩,fun u z hz => by simp [flow,force,ho u z hz]⟩,
    ⟨hy,⟨_,fun u z he => (hb u z he).2⟩,fun u z hz => by simp [contact,entropyRate,ho u z hz]⟩⟩

end Row
end Kernel

section Assembly

structure Data (L : ℕ) (κ ν : Type) where
  u : Fin L → ℝ
  w : κ → ℝ
  dest : ν
  D : Fin L → κ → ℝ
  col : Labels (Fin L) κ ν → GasMatrix
  Tad : Fin L → κ → GasMatrix
  Tak : Fin L → ν → GasMatrix
  Tkd : ν → κ → GasMatrix

private theorem send_eq {ι : Type} [Fintype ι] (Q : JointBook ι κ ν)
    (A : Labels ι κ ν → GasMatrix) : sumColumn A Q.send = ∑ i, Q.w i • A (ld i) :=
  send_column _ _ _

private theorem pay_eq {ι : Type} [Fintype ι] (Q : JointBook ι κ ν)
    (A : Labels ι κ ν → GasMatrix) : sumColumn A Q.pay = ∑ l, Q.u l • A (la l) :=
  send_column _ _ _

namespace Data

variable (d : Data L κ ν)

def starD := ∑ i, d.w i • d.col (ld i)
def starA := ∑ l, d.u l • d.col (la l)

def ad (l : Fin L) (i : κ) : Row :=
  ⟨d.D l i,d.col (la l),d.starD,d.col (ld i),d.col (lk d.dest),d.Tad l i⟩
def ak (l : Fin L) (r : ν) : Row :=
  ⟨0,d.col (la l),d.starD,d.starD,d.col (lk r),d.Tak l r⟩
def kd (r : ν) (i : κ) : Row :=
  ⟨0,d.starA,d.col (ld i),d.col (ld i),d.col (lk r),d.Tkd r i⟩

def book : JointBook (Fin L) κ ν where
  w := d.w
  u := d.u
  dest := d.dest
  D := d.D
  ad := fun l i => (d.ad l i).flow
  ak := fun l r => (d.ak l r).flow
  kd := fun r i => (d.kd r i).flow
  yad := fun l i => (d.ad l i).contact
  yak := fun l r => (d.ak l r).contact
  ykd := fun r i => (d.kd r i).contact

structure Ready (γ h a b : ℝ) (d : Data L κ ν)
    (p : Fin L → ℝ) (q : κ → ℝ) (k : ν → ℝ) : Prop where
  hh : 0 < h
  ha : 0 < a
  hb : 0 < b
  splitA : FullSplit d.u
  splitD : FullSplit d.w
  flag : ∀ l i, d.D l i = 0 ∨ d.D l i = 1
  ca : ∀ l, CloseColumn γ h 1 0 (-1) (d.col (la l))
  cd : ∀ i, CloseColumn γ h (-1) 0 (-1) (d.col (ld i))
  ck : ∀ r, CloseColumn γ h 0 (-1) 0 (d.col (lk r))
  pa : ∀ l, 0 ≤ p l
  pd : ∀ i, 0 ≤ q i
  pk : ∀ r, 0 ≤ k r
  ad : ∀ l i, Load γ a b 1 (p l) (q i) (d.Tad l i)
  ak : ∀ l r, Load γ a b 1 (p l) (k r) (d.Tak l r)
  kd : ∀ r i, Load γ a b (-1) (k r) (q i) (d.Tkd r i)

variable {d : Data L κ ν} {p : Fin L → ℝ} {q : κ → ℝ} {k : ν → ℝ}

omit [Fintype ν] in
theorem Ready.ad_valid (e : Ready γ h a b d p q k) (l : Fin L) (i : κ) :
    (d.ad l i).Valid γ h a b 1 (p l) (q i) :=
  ⟨⟨e.hh,e.flag l i,e.ca l,average e.splitD e.cd,e.cd i,e.ck d.dest⟩,
    Or.inl rfl,e.ha,e.hb,e.pa l,e.pd i,e.ad l i⟩

omit [Fintype ν] in
theorem Ready.ak_valid (e : Ready γ h a b d p q k) (l : Fin L) (r : ν) :
    (d.ak l r).Valid γ h a b 1 (p l) (k r) :=
  ⟨⟨e.hh,Or.inl rfl,e.ca l,average e.splitD e.cd,average e.splitD e.cd,e.ck r⟩,
    Or.inl rfl,e.ha,e.hb,e.pa l,e.pk r,e.ak l r⟩

omit [Fintype ν] in
theorem Ready.kd_valid (e : Ready γ h a b d p q k) (r : ν) (i : κ) :
    (d.kd r i).Valid γ h a b (-1) (k r) (q i) :=
  ⟨⟨e.hh,Or.inl rfl,average e.splitA e.ca,e.cd i,e.cd i,e.ck r⟩,
    Or.inr rfl,e.ha,e.hb,e.pk r,e.pd i,e.kd r i⟩

theorem Ready.solve (e : Ready γ h a b d p q k) :
    MatrixRows d.book h b p q k d.col d.Tad d.Tak d.Tkd := by
  refine ⟨e.flag,?_,?_,?_⟩
  · intro l i
    rw [send_eq]
    exact (e.ad_valid l i).solved
  · intro l r
    rw [send_eq]
    exact (e.ak_valid l r).solved
  · intro r i
    rw [pay_eq]
    exact (e.kd_valid r i).solved

end Data
end Assembly

section TrialFamily

variable {X : Type} [TopologicalSpace X]

theorem Regular.zero : Regular (fun (_ : X) (_ : ℝ × ℝ) => (0:ℝ)) :=
  ⟨fun _ => measurable_const,fun _ => Eventually.of_forall fun _ => continuousAt_const⟩

theorem Regular.weighted {ι : Type} [Fintype ι]
    {w : X → ℝ × ℝ → ι → ℝ} {U : X → ℝ × ℝ → ι → GasMatrix}
    (hw : ∀ i, Regular (fun v z => w v z i)) (hU : ∀ i, Regular (fun v z => U v z i)) :
    Regular (fun v z => ∑ i, w v z i • U v z i) := by
  refine ⟨fun v => Finset.measurable_fun_sum _
    (fun i _ => ((hw i).meas v).smul ((hU i).meas v)),?_⟩
  intro v
  filter_upwards [ae_all_iff.mpr (fun i => (hw i).cont v),
    ae_all_iff.mpr (fun i => (hU i).cont v)] with z h₁ h₂
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro i _
  exact (h₁ i).smul (h₂ i)

/-- Only the inputs of the local problems are prescribed. A trial-dependent
exceptional set is allowed in every continuity assertion. -/
structure Family (γ H h a b B : ℝ) (d : X → ℝ × ℝ → Data L κ ν) : Prop where
  u : ∀ l, Regular (fun v z => (d v z).u l)
  w : ∀ i, Regular (fun v z => (d v z).w i)
  flag : ∀ l i, Regular (fun v z => (d v z).D l i)
  contact : ∀ r, Regular (fun v z => if (d v z).dest = r then (1:ℝ) else 0)
  col : ∀ e, Regular (fun v z => (d v z).col e)
  ad : ∀ l i, Regular (fun v z => (d v z).Tad l i)
  ak : ∀ l r, Regular (fun v z => (d v z).Tak l r)
  kd : ∀ r i, Regular (fun v z => (d v z).Tkd r i)
  off : ∀ v z, z ∉ frame H → (d v z).Tad = 0 ∧ (d v z).Tak = 0 ∧ (d v z).Tkd = 0
  valid : ∀ v z, z ∈ frame H → ∃ p q k, Data.Ready γ h a b (d v z) p q k ∧
    (∀ l i, p l*q i ≤ B) ∧ (∀ l r, p l*k r ≤ B) ∧ (∀ r i, k r*q i ≤ B)

namespace Family

variable {d : X → ℝ × ℝ → Data L κ ν} (Hf : Family γ H h a b B d)

include Hf in
omit [Fintype ν] in
theorem sent : Regular (fun v z => (d v z).starD) :=
  Regular.weighted (w:=fun v z => (d v z).w) (U:=fun v z i => (d v z).col (ld i))
    Hf.w (fun _ => Hf.col _)

include Hf in
omit [Fintype ν] in
theorem paid : Regular (fun v z => (d v z).starA) :=
  Regular.weighted (w:=fun v z => (d v z).u) (U:=fun v z l => (d v z).col (la l))
    Hf.u (fun _ => Hf.col _)

include Hf in
theorem chosen : Regular (fun v z => (d v z).col (lk (d v z).dest)) := by
  have he := Regular.weighted (w:=fun v z r => if (d v z).dest = r then (1:ℝ) else 0)
    (U:=fun v z r => (d v z).col (lk r)) Hf.contact (fun r => Hf.col _)
  simpa [ite_smul] using he

include Hf in
theorem ad_rates (l : Fin L) (i : κ) :
    Kernel H (fun v z => (d v z).book.ad l i) ∧ Kernel H (fun v z => (d v z).book.yad l i) := by
  refine Row.kernels (r:=fun v z => (d v z).ad l i) (γ:=γ) (h:=h) (a:=a) (b:=b)
    (σ:=1) (B:=B) ⟨Hf.flag l i,Hf.col _,Hf.sent,Hf.col _,Hf.chosen,Hf.ad l i⟩ ?_ ?_
  · intro v z hz
    simp [Data.ad,(Hf.off v z hz).1]
  · intro v z hz
    obtain ⟨p,q,k,he,hb,_⟩ := Hf.valid v z hz
    exact ⟨_,_,he.ad_valid l i,hb l i⟩

include Hf in
omit [Fintype ν] in
theorem ak_rates (l : Fin L) (r : ν) :
    Kernel H (fun v z => (d v z).book.ak l r) ∧ Kernel H (fun v z => (d v z).book.yak l r) := by
  refine Row.kernels (r:=fun v z => (d v z).ak l r) (γ:=γ) (h:=h) (a:=a) (b:=b)
    (σ:=1) (B:=B) ⟨Regular.zero,Hf.col _,Hf.sent,Hf.sent,Hf.col _,Hf.ak l r⟩ ?_ ?_
  · intro v z hz
    simp [Data.ak,(Hf.off v z hz).2.1]
  · intro v z hz
    obtain ⟨p,q,k,he,_,hb,_⟩ := Hf.valid v z hz
    exact ⟨_,_,he.ak_valid l r,hb l r⟩

include Hf in
omit [Fintype ν] in
theorem kd_rates (r : ν) (i : κ) :
    Kernel H (fun v z => (d v z).book.kd r i) ∧ Kernel H (fun v z => (d v z).book.ykd r i) := by
  refine Row.kernels (r:=fun v z => (d v z).kd r i) (γ:=γ) (h:=h) (a:=a) (b:=b)
    (σ:=-1) (B:=B) ⟨Regular.zero,Hf.paid,Hf.col _,Hf.col _,Hf.col _,Hf.kd r i⟩ ?_ ?_
  · intro v z hz
    simp [Data.kd,(Hf.off v z hz).2.2]
  · intro v z hz
    obtain ⟨p,q,k,he,_,_,hb⟩ := Hf.valid v z hz
    exact ⟨_,_,he.kd_valid r i,hb r i⟩

include Hf in
omit [Fintype ν] in
theorem flag_le (l : Fin L) (i : κ) (v : X) (z : ℝ × ℝ) (hz : z ∈ frame H) :
    |(d v z).D l i| ≤ 1 := by
  obtain ⟨_,_,_,he,_⟩ := Hf.valid v z hz
  rcases he.flag l i with h|h <;> simp [h]

include Hf in
theorem native (e : Fin L ⊕ κ) :
    Kernel H (fun v z => nativeRate e (d v z).book) := by
  cases e with
  | inl l =>
    exact (Kernel.sum (F:=fun i v z => (d v z).book.ad l i)
      (fun i => (Hf.ad_rates l i).1)).add
      (Kernel.sum (F:=fun r v z => (d v z).book.ak l r) (fun r => (Hf.ak_rates l r).1))
  | inr i =>
    exact (Kernel.sum (F:=fun l v z => -((d v z).D l i * (d v z).book.ad l i))
      (fun l => ((Hf.ad_rates l i).1.weight (Hf.flag l i) (Hf.flag_le l i)).neg)).add
      (Kernel.sum (F:=fun r v z => (d v z).book.kd r i) (fun r => (Hf.kd_rates r i).1))

include Hf in
theorem outgoing (e : Fin L ⊕ κ) :
    Kernel H (fun v z => outgoingRate e (d v z).book) := by
  cases e with
  | inl l =>
    exact Kernel.sum (F:=fun r v z => ∑ i, (d v z).book.kd r i)
      (fun r => Kernel.sum (F:=fun i v z => (d v z).book.kd r i)
        (fun i => (Hf.kd_rates r i).1))
  | inr i =>
    have had (l : Fin L) (j : κ) : Kernel H
        (fun v z => (1 + (d v z).D l j) * (d v z).book.ad l j) := by
      apply (Hf.ad_rates l j).1.weight (B:=2)
      · exact ⟨fun v => measurable_const.add ((Hf.flag l j).meas v),
          fun v => ((Hf.flag l j).cont v).mono fun _ h => continuousAt_const.add h⟩
      · intro v z hz
        exact (abs_add_le _ _).trans (by linarith [Hf.flag_le l j v z hz,abs_one (α:=ℝ)])
    exact (Kernel.sum (F:=fun l v z => ∑ j, (1+(d v z).D l j)*(d v z).book.ad l j)
      (fun l => Kernel.sum (F:=fun j v z => (1+(d v z).D l j)*(d v z).book.ad l j)
        (had l))).add
      (Kernel.sum (F:=fun l v z => ∑ r, (d v z).book.ak l r)
        (fun l => Kernel.sum (F:=fun r v z => (d v z).book.ak l r)
          (fun r => (Hf.ak_rates l r).1)))

include Hf in
theorem acoustic [FirstCountableTopology X] (e : Fin L ⊕ κ)
    (hN : 0 < N) (hc : IsCutProfile H₀) (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    {Y : X → κ → ℝ → ℝ} (hY : Continuous Y)
    (hw : ∀ v z, ((d v z).u,(d v z).w) = M.routing hN H₀ (Y v) z)
    (back : Bool) {initial : X → ℝ} (hi : Continuous initial) :
    ∃ U : C(X,C(↥(Icc (0:ℝ) H),ℝ)), ∀ v t,
      U v t = clipped H back initial (fun u z => (d u z).book.jointRate (Sum.inl e)) v t := by
  obtain ⟨_,hn⟩ := (Hf.native e).packet
  obtain ⟨_,ho⟩ := (Hf.outgoing e).packet
  exact M.acoustic_map (Q:=fun v z => (d v z).book) e hN hc hf hY hw hn ho back hi

end Family
end TrialFamily

section AllLabels

variable {X : Type} [TopologicalSpace X] {d : X → ℝ × ℝ → Data L κ ν}
    (Hf : Family γ H h a b B d)

include Hf in
theorem Family.stationary (r : ν) : Kernel H (fun v z => (d v z).book.jointRate (lk r)) := by
  have hy := Kernel.sum (F:=fun l v z => ∑ i, (d v z).book.yad l i)
    (fun l => Kernel.sum (F:=fun i v z => (d v z).book.yad l i)
      (fun i => (Hf.ad_rates l i).2))
  have hy' := hy.weight (Hf.contact r) (B:=1) (by intro u z _; split <;> simp)
  have h₁ := Kernel.sum (F:=fun l v z => (d v z).book.yak l r)
    (fun l => (Hf.ak_rates l r).2)
  have h₂ := Kernel.sum (F:=fun i v z => (d v z).book.ykd r i)
    (fun i => (Hf.kd_rates r i).2)
  have he (v) (z) : (d v z).book.jointRate (lk r) =
      (if (d v z).dest = r then (1:ℝ) else 0) * (∑ l, ∑ i, (d v z).book.yad l i) +
        (∑ l, (d v z).book.yak l r) + ∑ i, (d v z).book.ykd r i := by
    rw [JointBook.stationary]
    simp [Data.book,ite_mul]
  simp_rw [he]
  exact (hy'.add h₁).add h₂

private theorem probability_le {ι : Type} [Fintype ι] {w : ι → ℝ} (h : FullSplit w) (i : ι) :
    |w i| ≤ 1 := by
  rw [abs_of_nonneg (h.1 i)]
  exact (Finset.single_le_sum (f:=w) (fun i _ => h.1 i) (Finset.mem_univ i)).trans h.2.le

include Hf in
theorem Family.rates (e : Labels (Fin L) κ ν) :
    Kernel H (fun v z => (d v z).book.jointRate e) := by
  rcases e with (l|i)|r
  · have he (v) (z) : (d v z).book.jointRate (la l) =
        nativeRate (Sum.inl l) (d v z).book +
        (d v z).u l * outgoingRate (Sum.inl l) (d v z).book := by
      rw [JointBook.left]
      simp [nativeRate,outgoingRate,JointBook.amount,Finset.sum_neg_distrib,Data.book]
    change Kernel H (fun v z => (d v z).book.jointRate (la l))
    simp_rw [he]
    refine (Hf.native _).add ((Hf.outgoing _).weight (Hf.u l) (B:=1) ?_)
    intro v z hz
    obtain ⟨_,_,_,h,_⟩ := Hf.valid v z hz
    exact probability_le h.splitA l
  · have he (v) (z) : (d v z).book.jointRate (ld i) =
        nativeRate (Sum.inr i) (d v z).book +
        (d v z).w i * outgoingRate (Sum.inr i) (d v z).book := (d v z).book.right i
    change Kernel H (fun v z => (d v z).book.jointRate (ld i))
    simp_rw [he]
    refine (Hf.native _).add ((Hf.outgoing _).weight (Hf.w i) (B:=1) ?_)
    intro v z hz
    obtain ⟨_,_,_,h,_⟩ := Hf.valid v z hz
    exact probability_le h.splitD i
  · exact Hf.stationary r

include Hf in
theorem Family.clipped_update [FirstCountableTopology X]
    (e : Labels (Fin L) κ ν) (back : Bool) {initial : X → ℝ} (hi : Continuous initial) :
    ∃ U : C(X,C(↥(Icc (0:ℝ) H),ℝ)), ∀ v t,
      U v t = clipped H back initial (fun u z => (d u z).book.jointRate e) v t := by
  obtain ⟨_,hp⟩ := (Hf.rates e).packet
  exact hp.clipped_path H back hi

omit [Fintype κ] [Fintype ν] in
theorem routed (hN : 0 < N) (hc : IsCutProfile H₀)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    {Y : X → κ → ℝ → ℝ} (hY : Continuous Y)
    (hw : ∀ v z, ((d v z).u,(d v z).w) = M.routing hN H₀ (Y v) z) :
    (∀ l, Regular (fun v z => (d v z).u l)) ∧
    (∀ i, Regular (fun v z => (d v z).w i)) := by
  have he (v) (z) : (d v z).u = (M.routing hN H₀ (Y v) z).1 := congrArg Prod.fst (hw v z)
  have he' (v) (z) : (d v z).w = (M.routing hN H₀ (Y v) z).2 := congrArg Prod.snd (hw v z)
  constructor
  · intro l
    simp_rw [he]
    exact ⟨fun v => (measurable_pi_apply _).comp (M.measurable_routing hN H₀ _).fst,
      fun _ => Eventually.of_forall fun z =>
        ((continuous_apply l).comp ((M.continuous_routing hN hc hf z).comp hY).fst).continuousAt⟩
  · intro i
    simp_rw [he']
    exact ⟨fun v => (measurable_pi_apply _).comp (M.measurable_routing hN H₀ _).snd,
      fun _ => Eventually.of_forall fun z =>
        ((continuous_apply i).comp ((M.continuous_routing hN hc hf z).comp hY).snd).continuousAt⟩

end AllLabels

end RateMap
end Glass.Reverse12.Weighted
