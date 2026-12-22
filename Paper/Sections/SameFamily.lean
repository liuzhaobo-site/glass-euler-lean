import Paper.Sections.RunMixing
import Paper.Sections.MeshSchedule

/-! §§7.2–3, 8.3, 9.3. The velocities stored in the trial need not
be identified with pointwise derivatives at switching times. Overlapping
a leaves actually have identical weight rows and hence identical fields. -/
noncomputable section
open Set Real
open scoped Classical
namespace Glass

variable {L : ℕ} {H t w : ℝ} {H₀ φ : ℝ → ℝ} {Y : Fin L → ℝ} {i j k : Fin L}

/-- Read the positive-weight equivalence at unit scale and time 1-r. -/
private theorem gap_test (hc : IsCutProfile H₀) {r : ℝ} (hr : 0 < r) (Y : Fin L → ℝ)
    (i j : Fin L) :
    orderedGap Y i j < r ↔ 0 < groupWeight H₀ 1 Y (1-r) i j := by
  by_cases he : i = j
  · subst j
    simp [groupWeight,cutArray,orderedGap,hr]
  simp [groupWeight,cutArray,he,cutWeight_pos hc one_pos]

private theorem gap_trans (hc : IsCutProfile H₀) {r : ℝ} (hr : 0 < r)
    (hi : orderedGap Y i j < r) (hj : orderedGap Y j k < r) : orderedGap Y i k < r :=
  (gap_test hc hr Y i k).mpr ((group_equivalence hc one_pos Y (1-r)).trans
    ((gap_test hc hr Y i j).mp hi) ((gap_test hc hr Y j k).mp hj))

private theorem near_gap (hc : IsCutProfile H₀) {r : ℝ} (hr : 0 < r)
    (hy : Monotone Y) (hn : |Y j - Y i| < r) : orderedGap Y i j < r := by
  rw [gap_test hc hr,groupWeight_pos hc one_pos]
  intro a b hab ha hb
  simp only [one_pow,sqrt_one,one_mul,mul_one,sub_sub_cancel]
  rcases le_total i j with h|h
  · have hi := hy (show i ≤ a by omega)
    have hj := hy (show b ≤ j by omega)
    linarith only [hi,hj,(abs_lt.mp hn).2]
  · have hi := hy (show j ≤ a by omega)
    have hj := hy (show b ≤ i by omega)
    linarith only [hi,hj,(abs_lt.mp hn).1]

private theorem weight_flat (hc : IsCutProfile H₀) (hw : w ∈ Ioc (0:ℝ) (1/16))
    (ht : t * √w ≤ 1/2) (hn : orderedGap Y i j < 2*w^5) :
    groupWeight H₀ w Y t i j = 1 := by
  have hw₀ := hw.1
  have hr := sqrt_pos.mpr hw₀
  have he : t / √w * w^5 = w^4 * t * √w := by
    field_simp
    rw [sq_sqrt hw₀.le]
  unfold groupWeight cutArray
  split
  · rfl
  apply hc.right
  rw [le_sub_iff_add_le,le_div_iff₀ (pow_pos hw₀ _),add_mul,he]
  have hp : 0 < w^4 := by positivity
  linarith only [hp,hn,mul_le_mul_of_nonneg_left ht hp.le,
    mul_le_mul_of_nonneg_left hw.2 hp.le]

/-- Identical cut rows for centres initially closer than two shape radii. -/
theorem groupWeight_near_eq (hc : IsCutProfile H₀) (hw : w ∈ Ioc (0:ℝ) (1/16))
    (ht : t * √w ≤ 1/2) (hy : Monotone Y) (hn : |Y j - Y i| < 2*w^5) :
    groupWeight H₀ w Y t i = groupWeight H₀ w Y t j := by
  have hδ : 0 < 2*w^5 := by have := hw.1; positivity
  have hij := near_gap hc hδ hy hn
  have hji : orderedGap Y j i < 2*w^5 := by rwa [orderedGap_symm]
  funext k
  by_cases h : orderedGap Y i k < 2*w^5
  · rw [weight_flat hc hw ht h,weight_flat hc hw ht (gap_trans hc hδ hji h)]
  have hi := le_of_not_gt h
  have hj := le_of_not_gt (fun hg => h (gap_trans hc hδ hij hg))
  have he : orderedGap Y i k = orderedGap Y j k := by
    rcases lt_trichotomy (orderedGap Y i k) (orderedGap Y j k) with hl|hl|hl
    · exact (lt_irrefl _ (gap_trans hc (hδ.trans_le hj) (hji.trans_le hj) hl)).elim
    · exact hl
    · exact (lt_irrefl _ (gap_trans hc (hδ.trans_le hi) (hij.trans_le hi) hl)).elim
  have hi' : i ≠ k := by rintro rfl; simp [orderedGap,hδ] at h
  have hj' : j ≠ k := by
    rintro rfl
    exact h hij
  simp only [groupWeight,cutArray,ite_eq_right hi',ite_eq_right hj',he]

private theorem density_close {ι : Type} {z : SpeedBand} {F : TrialBand ι z H}
    {i j : ι} {x : ℝ} (hk : IsLeafKernel φ) (hw : 0 < w)
    (hf : ∀ l, F.φ l = leafShape φ (w^5))
    (hq : F.labelDensity t x i * F.labelDensity t x j ≠ 0) :
    |F.X j t - F.X i t| < 2*w^5 := by
  have h (l) (h' : F.labelDensity t x l ≠ 0) : |x - F.X l t| < w^5 := by
    by_contra! hn
    exact h' (by rw [TrialBand.labelDensity,hf,leafShape_zero hk (pow_pos hw _) hn,mul_zero])
  have hi := abs_lt.mp (h i (left_ne_zero_of_mul hq))
  have hj := abs_lt.mp (h j (right_ne_zero_of_mul hq))
  rw [abs_lt]
  constructor <;> linarith only [hi,hj]

theorem SharedSpeed.blend_overlap {a : TrialBand (Fin L) .a H} (hs : SharedSpeed a H₀ w)
    (hc : IsCutProfile H₀) (hw : w ∈ Ioc (0:ℝ) (1/16)) (hH : H * √w ≤ 1/2)
    (hk : IsLeafKernel φ) (hf : ∀ l, a.φ l = leafShape φ (w^5))
    (ht : t ∈ Icc 0 H) (ha : ∀ l j, groupWeight H₀ w (fun i => a.X i 0) t l j = 0 →
      2*w^5 ≤ |a.X j t - a.X l t|) {x : ℝ}
    (hq : a.labelDensity t x i * a.labelDensity t x j ≠ 0) :
    blendMass (groupWeight H₀ w (fun l => a.X l 0) t) (fun l => a.m l t) i =
      blendMass (groupWeight H₀ w (fun l => a.X l 0) t) (fun l => a.m l t) j := by
  have hn := density_close hk hw.1 hf hq
  have hp : 0 < groupWeight H₀ w (fun l => a.X l 0) t i j := by
    by_contra h
    exact hn.not_ge (ha i j (group_cross_zero hc hw.1 h).1)
  rw [a.group_spacing hc hw.1 ht hp (hs.2.2 i j)] at hn
  have he := groupWeight_near_eq (Y := fun l => a.X l 0) hc hw
    ((mul_le_mul_of_nonneg_right ht.2 (sqrt_nonneg w)).trans hH) hs.1 hn
  unfold blendMass
  rw [he]


variable {κ ν : Type} {N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

/-- The effective mass that enters the generator, distinct from the
actual transported mass. In the ordinary family this mass is zero. -/
structure MeshGenerators (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (S : Finset κ) : Prop where
  left : ∀ t ∈ Icc 0 H, ∀ l, F.R t (la l) = shockField γ (-1)
    (blendMass (groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0) t) (fun i => F.a.m i t) l)
  right : ∀ t ∈ Icc 0 H, ∀ i, F.R t (ld i) = shockField γ 1 (if i ∈ S then F.d.m i t else 0)

/-- The two spacing estimates other than principal-principal separation.
In the second one we compare an ordinary centre with a principal left edge. -/
structure MeshGaps (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (S : Finset κ) : Prop where
  split : ∀ t ∈ Icc 0 H, ∀ l j, groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0) t l j = 0 →
    2*(meshWidth 0 N)^5 ≤ |F.a.X j t - F.a.X l t|
  launch : ∀ t ∈ Icc 0 H, ∀ i ∉ S, 0 < F.d.m i t → ∀ j ∈ S,
    (meshWidth 0 N - (meshWidth 0 N)^5)/2 ≤ |F.d.X i t - (F.d.X j t - (meshWidth 0 N)^5)|

theorem MeshGaps.right_overlap (hs : MeshGaps F H₀ S)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (ht : t ∈ Icc 0 H)
    (hk : IsLeafKernel φ) (hf : ∀ l, F.d.φ l = leafShape φ ((meshWidth 0 N)^5))
    (hi : ∀ a b : S, a ≠ b → meshWidth 0 N < |F.d.X a 0 - F.d.X b 0|)
    (hp : ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
      (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t)
    {x : ℝ} {i j : κ} (hq : F.d.labelDensity t x i * F.d.labelDensity t x j ≠ 0) :
    i = j ∨ i ∉ S ∧ j ∉ S := by
  let w := meshWidth 0 N
  have h₀ : 0 < w := hw.1
  have hsmall : w^5 ≤ w*(1/16)^4 := by
    rw [show w^5 = w*w^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1.le hw.2 4) hw.1.le
  have hn : |F.d.X j t - F.d.X i t| < 2*w^5 := density_close hk hw.1 hf hq
  have hu (a b : S) (hne : a.val ≠ b.val) (hab : F.d.X a 0 ≤ F.d.X b 0) :
      2*w^5 ≤ F.d.X b t - F.d.X a t := by
    have h := hi b a fun he => hne (congrArg Subtype.val he.symm)
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
    change w < _ at h
    linarith only [h₀,h,hsmall,hp a b hab]
  have hv (a b : κ) (ha : a ∉ S) (hb : b ∈ S) (hq' : F.d.labelDensity t x a ≠ 0) :
      2*w^5 ≤ |F.d.X a t - F.d.X b t| := by
    have hm : 0 < F.d.m a t :=
      lt_of_le_of_ne (F.d.pos a t ht) (Ne.symm (left_ne_zero_of_mul hq'))
    have h : (w-w^5)/2 ≤ |F.d.X a t - (F.d.X b t - w^5)| := hs.launch t ht a ha hm b hb
    rw [show F.d.X a t - (F.d.X b t - w^5) = F.d.X a t - F.d.X b t + w^5 by ring] at h
    have hl := h.trans (abs_add_le _ _)
    rw [abs_of_pos (pow_pos h₀ _)] at hl
    linarith only [h₀,hsmall,hl]
  by_cases heq : i = j
  · exact Or.inl heq
  by_cases ha : i ∈ S
  · by_cases hb : j ∈ S
    · rcases le_total (F.d.X i 0) (F.d.X j 0) with h|h
      · exact ((abs_lt.mp hn).2.not_ge (hu ⟨i,ha⟩ ⟨j,hb⟩ heq h)).elim
      · rw [abs_sub_comm] at hn
        exact ((abs_lt.mp hn).2.not_ge (hu ⟨j,hb⟩ ⟨i,ha⟩ (Ne.symm heq) h)).elim
    exact (hn.not_ge (hv j i hb ha (right_ne_zero_of_mul hq))).elim
  by_cases hb : j ∈ S
  · rw [abs_sub_comm] at hn
    exact (hn.not_ge (hv i j ha hb (left_ne_zero_of_mul hq))).elim
  exact Or.inr ⟨ha,hb⟩

variable [Fintype κ] [Fintype ν] {γ b c : ℝ} {p : State}

theorem MeshGenerators.of_effective (hv : F.Valid γ p c b)
    (ha : ∀ t ∈ Icc 0 H, ∀ l, F.m t (la l) =
      blendMass (groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0) t) (fun i => F.a.m i t) l)
    (hd : ∀ t ∈ Icc 0 H, ∀ i, F.m t (ld i) = if i ∈ S then F.d.m i t else 0) :
    MeshGenerators γ F H₀ S := by
  constructor
  · intro t ht l
    rw [(hv.motion.left t ht l).2,ha t ht]
  · intro t ht i
    rw [(hv.motion.right t ht i).2,hd t ht]

theorem mesh_mixing (hv : F.Valid γ p c b) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hH : H * √(meshWidth 0 N) ≤ 1/2)
    (hk : IsLeafKernel φ) (hf : ∀ l, F.a.φ l = leafShape φ ((meshWidth 0 N)^5))
    (hg : ∀ i, F.d.φ i = leafShape φ ((meshWidth 0 N)^5))
    (hs : SharedSpeed F.a H₀ (meshWidth 0 N))
    (hm : MeshGenerators γ F H₀ S) (he : MeshGaps F H₀ S)
    (hi : ∀ a b : S, a ≠ b → meshWidth 0 N < |F.d.X a 0 - F.d.X b 0|)
    (hp : ∀ t ∈ Icc 0 H, ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
      (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t)
    (t : ℝ) (ht : t ∈ Icc 0 H) (x : ℝ) :
    let Z := stateMatrix γ (F.U t x)
    let q := fun e => bandsQ F.a F.d F.k t e x
    Z * gasBracket (mixR q (F.R t)) (mixPhi q (F.v t) (F.R t)) * Z⁻¹ =
      -runMixSum γ F t x := by
  refine run_mixing hv ht x ?_ ?_
  · intro i j hq
    right
    rw [hm.left t ht i,hm.left t ht j,
      hs.blend_overlap hc hw hH hk hf ht (he.split t ht) hq]
  · intro i j hq
    right
    rcases he.right_overlap hw ht hk hg hi (hp t ht) hq with rfl|⟨hi',hj'⟩
    · rfl
    rw [hm.right t ht i,hm.right t ht j,ite_eq_right hi',ite_eq_right hj']

theorem schedule_mixing (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {r : Fin (10*N) ≃ ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O S : Finset κ} {φ : ℝ → ℝ},
      0 < N → H * √(meshWidth 0 N) ≤ 1/2 →
      F.Valid γ (reference γ) c b → MeshSchedule J tag W F r i y O S φ →
      MeshRows γ F H₀ r tag i S → PrincipalMotion γ F S →
      SharedSpeed F.a H₀ (meshWidth 0 N) → MeshGenerators γ F H₀ S → MeshGaps F H₀ S →
      ∀ t ∈ Icc 0 H, ∀ x,
      let Z := stateMatrix γ (F.U t x)
      let q := fun e => bandsQ F.a F.d F.k t e x
      Z * gasBracket (mixR q (F.R t)) (mixPhi q (F.v t) (F.R t)) * Z⁻¹ =
        -runMixSum γ F t x := by
  obtain ⟨ε,hε,hsep⟩ := principal_separation hg hH
  refine ⟨ε,hε,?_⟩
  intro b hb c hc' κ ν _ _ L N n J tag F W r i y O S φ hN hs hv hm hr hp hsh hf he
  have h := hsep b hb c hc' hv (hr.allPass hc hN hm) hm.table hm.cover hm.unique hp
  exact mesh_mixing hv hc hm.mesh.small hs hm.mesh.kernel (fun l => (hm.mesh.left l).2)
    (fun i => (hm.mesh.right i).2) hsh hf he (hm.table.starts_subtype hm.cover hm.unique) h


private theorem adjacent_mono {f : Fin L → ℝ}
    (h : ∀ i j : Fin L, j.val = i.val + 1 → f i ≤ f j) : Monotone f := by
  cases L with
  | zero => intro i; exact Fin.elim0 i
  | succ L => exact Fin.monotone_iff_le_succ.mpr fun i => h i.castSucc i.succ rfl

/-- It suffices to keep half the original spacing across each adjacent
split. Before the split, the spacing is preserved without any loss. -/
theorem SharedSpeed.split_of_adjacent {a : TrialBand (Fin L) .a H}
    (hs : SharedSpeed a H₀ w) (hc : IsCutProfile H₀)
    (hw : w ∈ Ioc (0:ℝ) (1/16)) (hH : H * √w ≤ 1/2) (ht : t ∈ Icc 0 H)
    (hadj : ∀ i j : Fin L, j.val = i.val + 1 →
      groupWeight H₀ w (fun k => a.X k 0) t i j = 0 →
      (a.X j 0 - a.X i 0)/2 ≤ a.X j t - a.X i t) :
    ∀ i j, groupWeight H₀ w (fun k => a.X k 0) t i j = 0 →
      2*w^5 ≤ |a.X j t - a.X i t| := by
  have hmono : Monotone (fun i => a.X i t - a.X i 0 / 2) := by
    refine adjacent_mono fun i j hij => ?_
    by_cases he : 0 < groupWeight H₀ w (fun k => a.X k 0) t i j
    · have hi : a.X i 0 ≤ a.X j 0 := hs.1 (by omega : i ≤ j)
      linarith only [hi,a.group_spacing hc hw.1 ht he (hs.2.2 i j)]
    linarith only [hadj i j hij (group_cross_zero hc hw.1 he).1]
  have hgap (i j : Fin L) (hij : i < j)
      (he : groupWeight H₀ w (fun k => a.X k 0) t i j = 0) :
      2*w^5 ≤ a.X j t - a.X i t := by
    have hg := group_separation (X := fun k => a.X k 0)
      hc hw.1 hs.1 ht hH hij (not_lt.mpr he.le) rfl
    have hp := mul_le_mul_of_nonneg_left hw.2 (pow_nonneg hw.1.le 4)
    change w^4 / 2 ≤ a.X j 0 - a.X i 0 at hg
    have hm := hmono hij.le
    change a.X i t - a.X i 0 / 2 ≤ a.X j t - a.X j 0 / 2 at hm
    linarith only [hm,hg,hp,pow_nonneg hw.1.le 4]
  intro i j he
  rcases lt_trichotomy i j with h|rfl|h
  · exact (hgap i j h he).trans (le_abs_self _)
  · simp [groupWeight,cutArray] at he
  rw [groupWeight_symm] at he
  rw [abs_sub_comm]
  exact (hgap j i h he).trans (le_abs_self _)

end Glass
