import Paper.Sections.MeshSup
import Paper.Sections.EarlyWindow

/-! §8.5. A principal d label with positive initial mass crosses every
point of the mesh. This also bounds the supremum on the smaller cell strip. -/
open Set Real
namespace Glass
variable {ι κ ν : Type} {H C K V w : ℝ} {φ : ℝ → ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν} {c : ν → ℝ} {J : Finset ι} {O : Finset κ}

def CellAcoustic (a : TrialBand ι .a H) (d : TrialBand κ .d H) : Set (ℝ × ℝ) :=
  {p ∈ MeshAcoustic a d | p.2 ∈ Icc (-(1:ℝ)/8) (9/8)}

variable [Fintype ι] [Fintype κ] [Fintype ν]

theorem MeshPlan.principal_cross (hm : MeshPlan a d k P c J O φ w) (hH : 512 ≤ H)
    (hs : TotalStrength a d k P C K V) (i : κ) (hi : i ∉ O) (hp : 0 < d.m i 0)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 2) :
    ∃ t ∈ Icc 0 H, d.X i t = x ∧ 0 < d.labelDensity t x i ∧ |x+t/2-H/4| ≤ 107 := by
  obtain ⟨u,hu,hy,hτ⟩ := hm.principal i hi
  have hh := hu.1.trans hu.2
  have hv := (hm.right i).1
  have h₀ := (acoustic_secants (d.lip i) hv (left_mem_Icc.mpr hh) hu hu.1).2
  have h₁ := (acoustic_secants (d.lip i) hv hu (right_mem_Icc.mpr hh) hu.2).2
  have hx' : x ∈ Icc (d.X i H) (d.X i 0) :=
    ⟨by linarith only [h₁,hH,hy.2,hx.1,(abs_le.mp hτ).2],
     by linarith only [h₀,hH,hy.1,hx.2,(abs_le.mp hτ).1]⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hh (d.lip i).continuousOn hx'
  have hmass : 0 < d.m i t :=
    (mul_pos (exp_pos _) hp).trans_le (hs.principalD i 0 t le_rfl ht.1 ht.2).2
  have hcore : 0 < φ 0 :=
    (show (0:ℝ) < 1/2 by norm_num).trans_le (hm.kernel.lower 0 (by norm_num))
  have hpos : 0 < d.labelDensity t x i := by
    rw [TrialBand.labelDensity,he,sub_self,(hm.right i).2,leafShape,zero_div]
    exact mul_pos hmass (mul_pos (inv_pos.mpr (pow_pos hm.small.1 5)) hcore)
  exact ⟨t,ht,he,hpos,(hm.principal_window i hi ht hx hpos).2⟩

theorem MeshPlan.cell_sup (hm : MeshPlan a d k P c J O φ w) (hH : 512 ≤ H)
    (hs : TotalStrength a d k P C K V) (hn : ∃ i ∉ O, 0 < d.m i 0)
    (hb : ∀ p ∈ MeshAcoustic a d, p.2+p.1/2 ≤ H/4+107) :
    |sSup ((fun p : ℝ × ℝ => p.2+p.1/2) '' CellAcoustic a d) - H/4| ≤ 107 := by
  obtain ⟨i,hi,hp⟩ := hn
  have hx : (0:ℝ) ∈ Icc (-1:ℝ) 2 := by norm_num
  obtain ⟨t,ht,_,hpos,hw⟩ := hm.principal_cross hH hs i hi hp hx
  let S := (fun p : ℝ × ℝ => p.2+p.1/2) '' CellAcoustic a d
  have hs₀ : 0+t/2 ∈ S :=
    ⟨(t,0),⟨⟨ht,hx,Or.inr ⟨i,hpos⟩⟩,by norm_num⟩,rfl⟩
  have hu : ∀ z ∈ S, z ≤ H/4+107 := by
    rintro _ ⟨p,hp',rfl⟩
    exact hb p hp'.1
  have h₁ := le_csSup (show BddAbove S from ⟨_,hu⟩) hs₀
  have h₂ := csSup_le (show S.Nonempty from ⟨_,hs₀⟩) hu
  change |sSup S - H/4| ≤ 107
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,(abs_le.mp hw).1]

end Glass
