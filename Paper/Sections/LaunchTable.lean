import Paper.Sections.LaunchStencil
import Paper.Sections.SweptCount

/-! §8.1. Extended spatial grid and launch times. The half-cell shift is
the same in the extended grid and in the mesh supporting the crossings. -/
noncomputable section
open Set Real
open scoped Classical
namespace Glass

variable {H t : ℝ} {N : ℕ} {κ : Type} {S : Finset κ}

abbrev LaunchBatch (H : ℝ) (N : ℕ) := Fin ⌈H/meshWidth 0 N⌉₊
abbrev LaunchSlot (H : ℝ) (N : ℕ) := LaunchBatch H N × Fin (24*N)

def launchTime (j : LaunchBatch H N) : ℝ := j.val * meshWidth 0 N

def launchCenter (N : ℕ) (i : Fin (24*N)) :=
  -1 + i.val * meshWidth 0 N + meshWidth 0 N / 2

theorem launchTime_mem (hw : 0 < meshWidth 0 N) (j : LaunchBatch H N) :
    launchTime j ∈ Ico (0:ℝ) H :=
  (swept_step_iff hw j.val).mp j.isLt

theorem launchTime_injective (hw : 0 < meshWidth 0 N) :
    Function.Injective (launchTime (N:=N) (H:=H)) := by
  intro i j he
  exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hw.ne' he : (i.val:ℝ) = j.val))

theorem launchTime_step (hw : 0 < meshWidth 0 N) (ht : t ∈ Ico 0 H) :
    ∃ j : LaunchBatch H N, t ∈ Ico (launchTime j) (launchTime j + meshWidth 0 N) := by
  let w := meshWidth 0 N
  have hn : 0 ≤ t/w := div_nonneg ht.1 hw.le
  have hl := (le_div_iff₀ hw).mp (Nat.floor_le hn)
  have hu := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (t/w))
  rw [add_mul,one_mul] at hu
  refine ⟨⟨⌊t/w⌋₊,Nat.lt_ceil.mpr ((lt_div_iff₀ hw).mpr (hl.trans_lt ht.2))⟩,hl,hu⟩

theorem launchTime_unique (hw : 0 < meshWidth 0 N) (ht : t ∈ Ico 0 H) :
    ∃! j : LaunchBatch H N, t ∈ Ico (launchTime j) (launchTime j + meshWidth 0 N) := by
  have he (j : LaunchBatch H N)
      (hj : t ∈ Ico (launchTime j) (launchTime j + meshWidth 0 N)) :
      ⌊t / meshWidth 0 N⌋₊ = j.val := by
    apply (Nat.floor_eq_iff (div_nonneg ht.1 hw.le)).mpr
    refine ⟨(le_div_iff₀ hw).mpr hj.1,(div_lt_iff₀ hw).mpr ?_⟩
    rw [add_mul,one_mul]
    exact hj.2
  obtain ⟨j,hj⟩ := launchTime_step hw ht
  exact ⟨j,hj,fun k hk => Fin.ext ((he k hk).symm.trans (he j hj))⟩

theorem launchCenter_sep (hw : 0 < meshWidth 0 N) {i j : Fin (24*N)} (hi : i ≠ j) :
    meshWidth 0 N ≤ |launchCenter N i - launchCenter N j| := by
  have hn : (i.val : ℤ) - j.val ≠ 0 := by omega
  have h₀ : (1 : ℤ) ≤ |(i.val : ℤ) - j.val| := by have := abs_pos.mpr hn; omega
  have hdiff : (1 : ℝ) ≤ |(i.val : ℝ) - j.val| := by exact_mod_cast h₀
  unfold launchCenter
  rw [add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,← sub_mul,abs_mul,abs_of_pos hw]
  exact le_mul_of_one_le_left hw.le hdiff

private theorem width_product (hN : 0 < N) : (N:ℝ)*meshWidth 0 N = 1/8 := by
  unfold meshWidth
  push_cast
  field_simp
  ring

theorem launchCenter_mem (i : Fin (24*N)) : launchCenter N i ∈ Ioo (-1:ℝ) 2 := by
  have hN : 0 < N := by have := i.isLt; omega
  have hu : (i.val:ℝ)+1 ≤ 24*N := by exact_mod_cast i.isLt
  have hw := mesh_width_pos 0 hN
  unfold launchCenter
  constructor
  · linarith only [hw,show 0 ≤ (i.val:ℝ)*meshWidth 0 N by positivity]
  · linarith only [hw,width_product hN,mul_le_mul_of_nonneg_right hu hw.le]

theorem launchCenter_cover (hN : 0 < N) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 2) :
    ∃ i : Fin (24*N), |x - launchCenter N i| ≤ meshWidth 0 N / 2 := by
  have hy : x + 7/8 ∈ Icc (meshEdge 0 N 0) (meshEdge 0 N (0+24*N)) := by
    unfold meshEdge
    push_cast
    constructor <;> linarith only [hx.1,hx.2,width_product hN]
  obtain ⟨r,hr,hl,hu⟩ := mesh_cover (j:=24*N) (by omega) hy
  have hr' := (Finset.mem_Ico.mp hr).2
  refine ⟨⟨r,by omega⟩,abs_le.mpr ?_⟩
  unfold meshEdge at hl hu
  push_cast at hu
  simp only [launchCenter]
  constructor <;> linarith only [hl,hu]

theorem launchOffset_le (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (u : Fin (10*N)) (i : Fin (launchSize (meshWidth 0 N))) :
    launchOffset (meshWidth 0 N) i ≤ 7*N + u.val := by
  have hN : 0 < N := by have := u.isLt; omega
  have ho := ((launchOffset_iff hw.1 _).mp ⟨i,rfl⟩).2
  have hs : √(meshWidth 0 N) ≤ 1/4 :=
    sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hw.2]⟩
  have h : (launchOffset (meshWidth 0 N) i : ℝ) ≤ 7*N := by
    apply le_of_mul_le_mul_right _ hw.1
    linarith only [ho,hs,width_product hN]
  exact (show launchOffset (meshWidth 0 N) i ≤ 7*N by exact_mod_cast h).trans
    (Nat.le_add_right _ _)

def launchIndex (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (u : Fin (10*N)) : Fin (launchSize (meshWidth 0 N)) ↪ Fin (24*N) where
  toFun i := ⟨7*N + u.val - launchOffset (meshWidth 0 N) i,by omega⟩
  inj' := by
    intro i j h
    have hi := launchOffset_le hw u i
    have hj := launchOffset_le hw u j
    have h' := congrArg Fin.val h
    dsimp only at h'
    unfold launchOffset at hi hj h'
    omega

theorem launchIndex_center (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (u : Fin (10*N)) (i : Fin (launchSize (meshWidth 0 N))) :
    launchCenter N (launchIndex hw u i) = launchGrid (meshWidth 0 N) (meshCenter N u) i := by
  have hN : 0 < N := by have := u.isLt; omega
  have hv : (launchIndex hw u i).val = 7*N + u.val - launchOffset (meshWidth 0 N) i := rfl
  simp only [launchCenter,hv,launchGrid,meshCenter,meshEdge]
  rw [Nat.cast_sub (launchOffset_le hw u i)]
  push_cast
  linarith only [width_product hN]


theorem launchIndex_complete (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (u : Fin (10*N)) (i : Fin (24*N)) :
    i ∈ range (launchIndex hw u) ↔ launchCenter N i ∈
      Icc (meshCenter N u - 2*√(meshWidth 0 N)) (meshCenter N u - √(meshWidth 0 N)) := by
  constructor
  · rintro ⟨k,rfl⟩
    rw [launchIndex_center]
    exact ((launchGrid_complete hw.1 _ _).mp ⟨k,rfl⟩).2
  intro hi
  have hN : 0 < N := by have := u.isLt; omega
  have he : launchCenter N i = meshCenter N u -
      (((7*N + u.val : ℕ) : ℝ) - i.val)*meshWidth 0 N := by
    unfold launchCenter meshCenter meshEdge
    push_cast
    linarith only [width_product hN]
  have hle : i.val ≤ 7*N + u.val := by
    have h : 0 ≤ (((7*N + u.val : ℕ) : ℝ) - i.val) := by
      apply nonneg_of_mul_nonneg_left _ hw.1
      linarith only [hi.2,he,sqrt_nonneg (meshWidth 0 N)]
    exact_mod_cast sub_nonneg.mp h
  rw [← Nat.cast_sub hle] at he
  obtain ⟨k,hk⟩ := (launchGrid_complete hw.1 _ _).mpr ⟨⟨_,he⟩,hi⟩
  refine ⟨k,?_⟩
  by_contra h
  have hh := launchCenter_sep hw.1 h
  rw [launchIndex_center,hk,sub_self,abs_zero] at hh
  exact hw.1.not_ge hh

end Glass
