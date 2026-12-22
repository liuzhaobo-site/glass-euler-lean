import Paper.Sections.EntryRemainder
import Paper.Sections.LateTargets

/-! §9.1. Split the complete sum, keeping exactly the earlier labels
whose entry time exists in the strip. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Glass

variable {H : ℝ} {κ ν : Type} {L N n : ℕ}
    {J : Finset (Fin L)} {tag : CellTag (Fin L) N n}
    {F : MeshRun (Fin L) κ ν N n H} {z : Slot J (n+1) (Fin (10*N))}

theorem TrialRun.Seeded.sum_labels (hi : F.Seeded J z tag) (m : Fin L → ℝ) :
    ∑ l, m l = (∑ l ∈ J, m l) + ∑ k, ∑ u, m (tag k u) := by
  have he : Jᶜ = univ.image (Function.uncurry tag) := by
    ext l
    simp only [mem_compl,hi.covers,mem_image,mem_univ,true_and,Prod.exists,
      Function.uncurry_apply_pair]
  rw [← sum_add_sum_compl J m,he,sum_image hi.distinct.injOn,Fintype.sum_prod_type]
  rfl

theorem TrialRun.Seeded.split_labels (hi : F.Seeded J z tag)
    (m : Fin L → ℝ) (P : Fin L → Prop) (hz : ∀ l, ¬ P l → m l = 0) (j : Fin (n+1)) :
    (∑ l, m l) - (∑ q : {q : Fin (n+1) × Fin (10*N) // q.1 < j ∧ P (tag q.1 q.2)},
      m (tag q.val.1 q.val.2)) =
      (∑ l ∈ J, m l) + ∑ k : Fin (n+1) with j.val ≤ k.val, ∑ u, m (tag k u) := by
  let p := fun q : Fin (n+1) × Fin (10*N) => q.1 < j ∧ P (tag q.1 q.2)
  let f := fun q : Fin (n+1) × Fin (10*N) => m (tag q.1 q.2)
  have he : (∑ q : Subtype p, f q.val) = ∑ k : Fin (n+1) with k < j, ∑ u, m (tag k u) := by
    rw [← sum_subtype (univ.filter p) (p := p) (by simp) f,sum_filter,
      Fintype.sum_prod_type,sum_filter]
    apply sum_congr rfl
    intro k _
    rw [ite_sum_zero]
    apply sum_congr rfl
    intro u _
    by_cases h : P (tag k u)
    · simp [f,h]
    · simp [f,h,hz _ h]
  rw [hi.sum_labels,he]
  have ht := univ.sum_filter_add_sum_filter_not (fun k : Fin (n+1) => k < j)
    (fun k => ∑ u, m (tag k u))
  simp only [not_lt,Fin.le_def] at ht
  linarith

end Glass
