import Paper.Sections.SameFamily
import Paper.Sections.EnvelopeSupport

/-! §8.3. Exclusion of inversions also for labels tied initially. -/
open Set
namespace Glass
variable {κ ν : Type} {H t : ℝ} {H₀ : ℝ → ℝ} {L N n : ℕ}
    {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

theorem MeshGaps.ordered (hg : MeshGaps F H₀ S) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hs : SharedSpeed F.a H₀ (meshWidth 0 N))
    (ht : t ∈ Icc 0 H) : Monotone (fun l => F.a.X l t) := by
  intro i j hij
  let d := fun s => F.a.X j s - F.a.X i s
  let r := (meshWidth 0 N)^5
  have hr : 0 < r := pow_pos hw.1 _
  have h₀ : 0 ≤ d 0 := sub_nonneg.mpr (hs.1 hij)
  have hd : ContinuousOn d (Icc 0 H) :=
    (F.a.lip j).continuousOn.sub (F.a.lip i).continuousOn
  change F.a.X i t ≤ F.a.X j t
  by_contra! he
  have hneg : d t < 0 := sub_neg.mpr he
  let v := max (d t) (-r)
  have hv : v < 0 := max_lt hneg (neg_neg_of_pos hr)
  obtain ⟨s,hs',heq⟩ := intermediate_value_Icc' ht.1 (hd.mono (Icc_subset_Icc_right ht.2))
    (show v ∈ Icc (d t) (d 0) from ⟨le_max_left _ _,hv.le.trans h₀⟩)
  have hmem : s ∈ Icc 0 H := ⟨hs'.1,hs'.2.trans ht.2⟩
  by_cases hp : 0 < groupWeight H₀ (meshWidth 0 N) (fun k => F.a.X k 0) s i j
  · have hf : d s = d 0 := F.a.group_spacing hc hw.1 hmem hp (hs.2.2 i j)
    exact hv.not_ge (heq ▸ (hf.symm ▸ h₀ : 0 ≤ d s))
  have hf : 2*r ≤ |d s| := hg.split s hmem i j (group_cross_zero hc hw.1 hp).1
  rw [heq,abs_of_neg hv] at hf
  linarith only [hf,hr,show -r ≤ v from le_max_right _ _]

end Glass
