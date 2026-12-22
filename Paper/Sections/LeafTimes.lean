import Paper.Sections.LeafTable
import Paper.Sections.LaunchTable
import Paper.Sections.DyadicTableEmbed
import Paper.Sections.DyadicHit

/-! §§8.5,9.1. A simultaneous continuous selection of all prescribed
times, with the actual moving intersections for the target leaves. -/
noncomputable section
open Set Real
open scoped Classical
namespace Glass.LeafTable

variable {H : ℝ} {N n : ℕ} {κ Ω : Type} [TopologicalSpace Ω]

theorem center_mem (hN : 0 < N) (u : Fin (10*N)) :
    meshCenter N u ∈ Icc (-1:ℝ) 2 := by
  obtain ⟨hl,hu⟩ := meshCenter_mem hN u
  exact ⟨by linarith,by linarith⟩

def site (H : ℝ) (N n : ℕ) (l : Fin (count H N n)) : ℝ :=
  Sum.elim (fun x : Target N n => meshCenter N x.2)
    (fun x => meshCenter N x.1 - 2*√(meshWidth 0 N)) ((index H N n).symm l)

theorem site_tag (j i) :
    site H N n (tag H N n j i) = meshCenter N i := by simp [site,tag]

theorem site_comp (u j) : site H N n (comp H N n (u,j)) =
    meshCenter N u - 2*√(meshWidth 0 N) := by
  change site H N n (index H N n (.inr (u,j))) = _
  simp [site]

theorem site_mem (hN : 0 < N) (hw : meshWidth 0 N ≤ 1/16) (l : Fin (count H N n)) :
    site H N n l ∈ Icc (-1:ℝ) 2 := by
  obtain ⟨⟨j,i⟩|⟨u,j⟩,rfl⟩ := (index H N n).surjective l
  · simpa [site] using center_mem hN i
  · change site H N n (comp H N n (u,j)) ∈ _
    rw [site_comp]
    have hs : √(meshWidth 0 N) ≤ 1/4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    obtain ⟨hl,hu⟩ := meshCenter_mem hN u
    constructor <;> linarith [Real.sqrt_nonneg (meshWidth 0 N)]

structure Timed (e : DyadicLabel N n ↪ κ) (D : κ → ℝ → ℝ)
    (τ : Fin (count H N n) → ℝ) : Prop where
  time : ∀ l, τ l ∈ Icc 0 H
  meet : ∀ j u, D (DyadicLabel.indices e j u) (τ (tag H N n j u)) = meshCenter N u
  window : ∀ j u, |τ (tag H N n j u)-H/2| ≤ 200
  batch : ∀ u j, τ (comp H N n (u,j)) = launchTime j

theorem times (hH : 512 ≤ H) (hN : 0 < N) (e : DyadicLabel N n ↪ κ)
    (D : Ω → κ → ℝ → ℝ)
    (hc : ∀ a, ContinuousOn (fun p : Ω × ℝ => D p.1 (e a) p.2) (univ ×ˢ Icc 0 H))
    (hs : ∀ z a, D z (e a) 0 = DyadicLabel.start H a)
    (hd : ∀ z a, StrictAntiOn (D z (e a)) (Icc 0 H) ∧
      ∀ t ∈ Icc 0 H, |D z (e a) t - D z (e a) 0 + t| ≤ 1) :
    ∃ τ : Ω → Fin (count H N n) → ℝ, Continuous τ ∧ ∀ z, Timed e (D z) (τ z) := by
  have hp : 0 ≤ H := by linarith
  have hwin (j : Fin (n+1)) (u : Fin (10*N)) (z : Ω) :=
    dyadic_crossing_window (j := j.val) hH (center_mem hN u)
      (Y := D z (DyadicLabel.indices e j u)) (hs z (DyadicLabel.ofCell j u))
      (hd z (DyadicLabel.ofCell j u)).2
  choose T hT ht using fun (j : Fin (n+1)) (u : Fin (10*N)) =>
    cell_hit (a := fun _ => meshCenter N u)
      (Y := fun z => D z (DyadicLabel.indices e j u)) hp
      (hc (DyadicLabel.ofCell j u)) (fun z => (hd z (DyadicLabel.ofCell j u)).1)
      continuous_const (fun z => (hwin j u z).1)
  let τ := fun (z : Ω) (l : Fin (count H N n)) =>
    Sum.elim (fun x : Target N n => T x.1 x.2 z)
      (fun x : Comp H N => launchTime x.2) ((index H N n).symm l)
  have htag (z : Ω) (j u) : τ z (tag H N n j u) = T j u z := by simp [τ,tag]
  have hcomp (z : Ω) (u j) : τ z (comp H N n (u,j)) = launchTime j := by
    change τ z (index H N n (.inr (u,j))) = _
    simp [τ]
  refine ⟨τ,continuous_pi fun l => ?_,fun z => ⟨?_,?_,?_,hcomp z⟩⟩
  · obtain ⟨⟨j,i⟩|x,rfl⟩ := (index H N n).surjective l
    · simpa [τ] using hT j i
    · simp [τ]
      exact continuous_const
  · intro l
    obtain ⟨⟨j,i⟩|⟨u,j⟩,rfl⟩ := (index H N n).surjective l
    · rw [show index H N n (.inl (j,i)) = tag H N n j i from rfl,htag]
      exact (ht j i z).1
    · rw [show index H N n (.inr (u,j)) = comp H N n (u,j) from rfl,hcomp]
      exact Ico_subset_Icc_self (launchTime_mem (mesh_width_pos 0 hN) j)
  · intro j u
    rw [htag]
    exact (ht j u z).2.1
  · intro j u
    rw [htag]
    exact ((hwin j u z).2.2 _ (ht j u z).1 (ht j u z).2.1).trans (by norm_num)

end Glass.LeafTable

