import Paper.Sections.MeshPlan

/-! §8.5. The traced potential has a genuine lower bound: a principal
d wave still has positive mass when its center reaches the assigned site. -/
open Set Real
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H C K V w : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν} {c : ν → ℝ} {J : Finset ι} {O : Finset κ}
    {φ : ℝ → ℝ}

theorem MeshPlan.principal_point (hm : MeshPlan a d k P c J O φ w)
    (hs : TotalStrength a d k P C K V) (hn : ∃ i ∉ O, 0 < d.m i 0) :
    ∃ p ∈ MeshAcoustic a d, H/4-101 ≤ p.2+p.1/2 := by
  obtain ⟨i,hi,hpos⟩ := hn
  obtain ⟨t,ht,hx,hτ⟩ := hm.principal i hi
  have hmass : 0 < d.m i t :=
    (mul_pos (exp_pos _) hpos).trans_le (hs.principalD i 0 t le_rfl ht.1 ht.2).2
  have hcore : 0 < φ 0 :=
    (show (0:ℝ) < 1/2 by norm_num).trans_le (hm.kernel.lower 0 (by norm_num))
  have hφ : 0 < d.labelDensity t (d.X i t) i := by
    rw [TrialBand.labelDensity,sub_self,(hm.right i).2,leafShape,zero_div]
    exact mul_pos hmass (mul_pos (inv_pos.mpr (pow_pos hm.small.1 5)) hcore)
  refine ⟨(t,d.X i t),⟨ht,hx,Or.inr ⟨i,hφ⟩⟩,?_⟩
  change H/4-101 ≤ d.X i t + t/2
  linarith only [hx.1,(abs_le.mp hτ).1]

theorem MeshPlan.sup (hm : MeshPlan a d k P c J O φ w)
    (hs : TotalStrength a d k P C K V) (hn : ∃ i ∉ O, 0 < d.m i 0)
    (hb : ∀ p ∈ MeshAcoustic a d, p.2+p.1/2 ≤ H/4+107) :
    |sSup ((fun p : ℝ × ℝ => p.2+p.1/2) '' MeshAcoustic a d) - H/4| ≤ 107 := by
  let S := (fun p : ℝ × ℝ => p.2+p.1/2) '' MeshAcoustic a d
  obtain ⟨p,hp,hl⟩ := hm.principal_point hs hn
  have hx : p.2+p.1/2 ∈ S := ⟨p,hp,rfl⟩
  have hu : ∀ z ∈ S, z ≤ H/4+107 := by
    rintro _ ⟨q,hq,rfl⟩
    exact hb q hq
  have h₁ : H/4-101 ≤ sSup S := hl.trans (le_csSup ⟨_,hu⟩ hx)
  have h₂ : sSup S ≤ H/4+107 := csSup_le ⟨_,hx⟩ hu
  change |sSup S - H/4| ≤ 107
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end Glass
