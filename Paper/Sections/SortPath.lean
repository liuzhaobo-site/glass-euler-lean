import Paper.Sections.SortDomain
import Paper.Sections.ContinuousTrials

/-! Lemma 6.1. Gluing the reconstructed paths uses joint continuity on
the full spacetime strip only. Agreement on chamber intersections is
stated for paths with the original labels, including tied centres. -/
noncomputable section
open Set
namespace Glass.LeafTable

variable {H c b : ℝ} {N n : ℕ}

theorem chamber_continuousOn_prod_subtype {Z Y : Type*} [TopologicalSpace Z]
    [TopologicalSpace Y] {t : Set Z} {g : Domain H c b N n × Z → Y}
    (hg : ∀ σ : Equiv.Perm (Fin (count H N n)),
      ContinuousOn (fun p : ↥(chamber (c:=c) (b:=b) σ) × Z => g (p.1.val,p.2))
        (univ ×ˢ t)) :
    ContinuousOn g (univ ×ˢ t) := by
  apply chamber_continuousOn_prod
  intro σ
  apply continuousOn_iff_continuous_domRestrict.mpr
  let C := chamber (c:=c) (b:=b) σ
  let q : ↥(C ×ˢ t) → ↥C × Z := fun p => (⟨p.val.1,p.property.1⟩,p.val.2)
  have hq : Continuous q :=
    (continuous_subtype_val.fst.subtype_mk (fun p => p.property.1)).prodMk
      continuous_subtype_val.snd
  exact (hg σ).comp_continuous hq (fun p => ⟨mem_univ _,p.property.2⟩)

theorem glue_path
    (U : ∀ σ : Equiv.Perm (Fin (count H N n)), ↥(chamber (c:=c) (b:=b) σ) → Path)
    (hU : ∀ σ, ContinuousOn (fun z : ↥(chamber (c:=c) (b:=b) σ) × ℝ × ℝ =>
      U σ z.1 z.2.1 z.2.2) (univ ×ˢ Icc 0 H ×ˢ Icc 0 1))
    (he : ∀ σ ρ x (h : x ∈ chamber σ) (k : x ∈ chamber ρ), U σ ⟨x,h⟩ = U ρ ⟨x,k⟩) :
    ∃ V : Domain H c b N n → Path, TrialContinuous H V ∧
      ∀ σ x (h : x ∈ chamber σ), V x = U σ ⟨x,h⟩ := by
  let V := Set.liftCover chamber U he chamber_cover
  have hv : ∀ σ x (h : x ∈ chamber σ), V x = U σ ⟨x,h⟩ :=
    fun _ _ h => Set.liftCover_of_mem h
  refine ⟨V,trial_continuous_of_joint ?_,hv⟩
  apply chamber_continuousOn_prod_subtype
  intro σ
  apply (hU σ).congr
  intro p _
  exact congrFun (congrFun (hv σ p.1.val p.1.property) p.2.1) p.2.2

end Glass.LeafTable
