import Paper.Sections.WaveInterval
import Paper.Sections.SweptCover

/-! §9.3. Even the gaps between consecutive leaves of one envelope
are covered by the swept tubes. -/
noncomputable section
open Set Real MeasureTheory
namespace Glass
variable {H t w : ℝ} {L : ℕ} {H₀ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}

theorem wave_cover (hc : IsCutProfile H₀) (hw : w ∈ Ioc (0:ℝ) (1/16))
    (ht : t ∈ Icc 0 H) (hs : SharedSpeed a H₀ w) (l : Fin L) :
    Icc (waveLeft a H₀ w t l) (waveRight a H₀ w t l) ⊆
      ⋃ k, Icc (a.X k t - 2*w^4) (a.X k t + 2*w^4) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,h₁,h₂,_⟩ := wave_edges hc hw.1 a t l
  have heq := group_equivalence hc hw.1 (fun k => a.X k 0) t
  have hp := heq.trans (heq.symm hi) hj
  rw [h₁,h₂]
  intro x hx
  have hw4 := pow_pos hw.1 4
  have hw5 : w^5 ≤ w^4 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right hw4.le (by linarith only [hw.2])
  change a.X i t-w^5 ≤ x ∧ x ≤ a.X j t+w^5 at hx
  apply mem_iUnion.mpr
  by_cases hxi : x ≤ a.X i t
  · exact ⟨i,by constructor <;> linarith only [hx.1,hxi,hw4,hw5]⟩
  by_cases hxj : a.X j t ≤ x
  · exact ⟨j,by constructor <;> linarith only [hx.2,hxj,hw4,hw5]⟩
  have hij : i ≤ j := by
    by_contra! hh
    have h := hs.1 hh.le
    dsimp at h
    linarith only [h,hxi,hxj,a.group_spacing hc hw.1 ht hp (hs.2.2 i j)]
  let S := Finset.univ.filter (fun k => i ≤ k ∧ k ≤ j ∧ a.X k t ≤ x)
  have hi' : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,hij,le_of_not_ge hxi⟩
  obtain ⟨k,hk,hmax⟩ := S.exists_max_image (fun k => k.val) ⟨i,hi'⟩
  obtain ⟨hik,hkj,hkx⟩ := (Finset.mem_filter.mp hk).2
  have hlt : k < j := lt_of_le_of_ne hkj (by rintro rfl; exact hxj hkx)
  let u : Fin L := ⟨k.val+1,by omega⟩
  have hku : u.val = k.val+1 := rfl
  have hux : x < a.X u t := by
    by_contra! h
    have hu : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,by omega,h⟩
    have := hmax u hu
    omega
  have hgap := (groupWeight_pos hc hw.1 _ _ _ _).mp hp k u hku (by omega) (by omega)
  have hsub := (group_interval hc hw.1 (group_interval hc hw.1 hp hik hkj).2
    (show k ≤ u by omega) (show u ≤ j by omega)).1
  have hd := a.group_spacing hc hw.1 ht hsub (hs.2.2 k u)
  have hn := mul_nonneg hw4.le (mul_nonneg ht.1 (sqrt_nonneg w))
  exact ⟨k,by constructor <;> linarith only [hkx,hux,hgap,hd,hn,hw4]⟩

end Glass
