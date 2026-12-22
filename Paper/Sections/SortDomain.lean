import Paper.Sections.LeafAttach
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.UnionLift
import Mathlib.Topology.LocallyFinite

/-! §§8–9. Closed sorting regions in the input space. The ordering
permutation need not be continuous or unique. At a tie the different
branches must agree on the full input in the original labelling. -/
noncomputable section
open Set
namespace Glass.LeafTable

variable {H c b : ℝ} {N n : ℕ}

def chamber (σ : Equiv.Perm (Fin (count H N n))) : Set (Domain H c b N n) :=
  {x | Monotone (fun l => x.2.val.1.1 (σ l))}

theorem chamber_closed (σ : Equiv.Perm (Fin (count H N n))) :
    IsClosed (chamber (c:=c) (b:=b) σ) := by
  have hc : Continuous (fun (x : Domain H c b N n) l => x.2.val.1.1 (σ l)) := by
    apply continuous_pi
    intro l
    exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd).fst.fst
  exact isClosed_monotone.preimage hc

theorem chamber_mem_sort (x : Domain H c b N n) :
    x ∈ chamber (Tuple.sort x.2.val.1.1) :=
  Tuple.monotone_sort x.2.val.1.1

theorem chamber_cover :
    (⋃ σ : Equiv.Perm (Fin (count H N n)), chamber (c:=c) (b:=b) σ) = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_,chamber_mem_sort x⟩

theorem chamber_ties {σ τ : Equiv.Perm (Fin (count H N n))} {x : Domain H c b N n}
    (hσ : x ∈ chamber σ) (hτ : x ∈ chamber τ) :
    ∀ l, x.2.val.1.1 (σ l) = x.2.val.1.1 (τ l) :=
  congrFun (Tuple.unique_monotone (f:=x.2.val.1.1) (σ:=σ) (τ:=τ) hσ hτ)

variable {Y : Type*} [TopologicalSpace Y]

theorem chamber_continuous {g : Domain H c b N n → Y}
    (hg : ∀ σ, ContinuousOn g (chamber σ)) : Continuous g :=
  (locallyFinite_of_finite _).continuous chamber_cover chamber_closed hg

theorem chamber_continuousOn_prod {Z : Type*} [TopologicalSpace Z]
    {g : Domain H c b N n × Z → Y} {t : Set Z}
    (hg : ∀ σ, ContinuousOn g (chamber σ ×ˢ t)) :
    ContinuousOn g (univ ×ˢ t) := by
  let D : Set (Domain H c b N n × Z) := univ ×ˢ t
  let C := fun σ : Equiv.Perm (Fin (count H N n)) =>
    {p : ↥D | p.val.1 ∈ chamber σ}
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (locallyFinite_of_finite C).continuous
  · exact eq_univ_of_forall fun p => mem_iUnion.mpr ⟨_,chamber_mem_sort p.val.1⟩
  · exact fun σ => (chamber_closed σ).preimage continuous_subtype_val.fst
  · intro σ
    exact (hg σ).comp continuous_subtype_val.continuousOn (fun p hp => ⟨hp,p.property.2⟩)

theorem glue_chamber_subtype
    (f : ∀ σ : Equiv.Perm (Fin (count H N n)), ↥(chamber (c:=c) (b:=b) σ) → Y)
    (hf : ∀ σ, Continuous (f σ))
    (he : ∀ σ τ x (hσ : x ∈ chamber σ) (hτ : x ∈ chamber τ), f σ ⟨x,hσ⟩ = f τ ⟨x,hτ⟩) :
    ∃ g : Domain H c b N n → Y, Continuous g ∧
      ∀ σ x (hσ : x ∈ chamber σ), g x = f σ ⟨x,hσ⟩ := by
  let C := chamber (H:=H) (c:=c) (b:=b) (N:=N) (n:=n)
  let g := Set.liftCover C f he chamber_cover
  refine ⟨g,?_,fun _ _ hσ => Set.liftCover_of_mem hσ⟩
  apply (locallyFinite_of_finite C).continuous chamber_cover chamber_closed
  intro σ
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h : (C σ).domRestrict g = f σ := funext fun x => Set.liftCover_coe (S:=C) (hf:=he) (hS:=chamber_cover) x
  rw [h]
  exact hf σ

theorem glue_chamber
    (f : Equiv.Perm (Fin (count H N n)) → Domain H c b N n → Y)
    (hf : ∀ σ, ContinuousOn (f σ) (chamber σ))
    (he : ∀ σ τ x, x ∈ chamber σ → x ∈ chamber τ → f σ x = f τ x) :
    ∃ g : Domain H c b N n → Y, Continuous g ∧
      ∀ σ x, x ∈ chamber σ → g x = f σ x :=
  glue_chamber_subtype (H:=H) (c:=c) (b:=b) (N:=N) (n:=n)
    (fun σ x => f σ x.val) (fun σ => (hf σ).domRestrict) he

end Glass.LeafTable
