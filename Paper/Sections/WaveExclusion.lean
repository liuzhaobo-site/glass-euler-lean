import Paper.Sections.WaveOrdering

/-! §9.3. Outside a positive-weight class no acoustic leaf of the
same family contributes density anywhere in the closed class envelope. -/
open Set
namespace Glass
variable {κ ν : Type} {H t x : ℝ} {H₀ φ : ℝ → ℝ} {L N n : ℕ}
    {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ} {i j k l : Fin L}

theorem MeshGaps.excluded (hg : MeshGaps F H₀ S) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hs : SharedSpeed F.a H₀ (meshWidth 0 N))
    (ht : t ∈ Icc 0 H)
    (hij : 0 < groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0) t i j)
    (hout : ¬0 < groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0) t i k)
    (hx : x ∈ Icc (F.a.X i t - (meshWidth 0 N)^5) (F.a.X j t + (meshWidth 0 N)^5)) :
    (meshWidth 0 N)^5 ≤ |x - F.a.X k t| := by
  have hmono := hg.ordered hc hw hs ht
  rcases le_total k i with hki|hik
  · have hd := hg.split t ht i k (group_cross_zero hc hw.1 hout).1
    rw [abs_of_nonpos (sub_nonpos.mpr (hmono hki))] at hd
    exact le_trans (by linarith only [hd,hx.1] : (meshWidth 0 N)^5 ≤ x - F.a.X k t)
      (le_abs_self _)
  have hjk : j ≤ k := le_of_not_gt fun h => hout (group_interval hc hw.1 hij hik h.le).1
  have hn : ¬0 < groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0) t j k :=
    fun he => hout ((group_equivalence hc hw.1 _ t).trans hij he)
  have hd := hg.split t ht j k (group_cross_zero hc hw.1 hn).1
  rw [abs_of_nonneg (sub_nonneg.mpr (hmono hjk))] at hd
  rw [abs_sub_comm]
  exact le_trans (by linarith only [hd,hx.2] : (meshWidth 0 N)^5 ≤ F.a.X k t - x)
    (le_abs_self _)

theorem MeshGaps.wave_exclusion (hg : MeshGaps F H₀ S) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hs : SharedSpeed F.a H₀ (meshWidth 0 N))
    (ht : t ∈ Icc 0 H) (hφ : IsLeafKernel φ)
    (hf : ∀ i, F.a.φ i = leafShape φ ((meshWidth 0 N)^5))
    (i j : waveGroup F.a H₀ (meshWidth 0 N) t l)
    (hx : x ∈ Icc (F.a.X i t - (meshWidth 0 N)^5) (F.a.X j t + (meshWidth 0 N)^5))
    (hout : ¬0 < groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0) t l k) :
    F.a.labelDensity t x k = 0 := by
  have he := group_equivalence hc hw.1 (fun i => F.a.X i 0) t
  have hd := hg.excluded hc hw hs ht (he.trans (he.symm i.property) j.property)
    (fun h => hout (he.trans i.property h)) hx
  rw [TrialBand.labelDensity,hf,leafShape_zero hφ (pow_pos hw.1 _) hd,mul_zero]

end Glass
