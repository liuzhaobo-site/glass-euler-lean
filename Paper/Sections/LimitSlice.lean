import Paper.Sections.Attain
import Paper.Sections.Transport
import Paper.Sections.ContactLimit

/-! Closed slice constraints under strong L¹ convergence. The norm and
essential variation remain bounded by the original joint budget. -/
open MeasureTheory Filter
open scoped Topology
namespace Glass

theorem slice_bounds_closed {γ L ρ δ : ℝ} {p : State} {F : ℕ → Profile} {f : Profile}
    (hg : 1 < γ) (hL : 0 < L) (hr : 0 < ρ) (hi : Integrable f (dx L))
    (hp : ∀ᵐ x ∂dx L, Physical γ (f x)) (hF : ∀ n, Near L p ρ (F n))
    (hs : ∀ n, ∀ᵐ x ∂dx L, |entropy γ (F n x) - entropy γ p| ≤ δ)
    (ht : Tendsto (fun n => l1 L (F n) f) atTop (𝓝 0)) :
    Near L p ρ f ∧ ∀ᵐ x ∂dx L, |entropy γ (f x) - entropy γ p| ≤ δ := by
  have hI : ∀ n, Integrable (F n) (dx L) := fun n => (hF n).1
  constructor
  · obtain ⟨g,hg',hu⟩ := slice_compact hL hr hF
    have h := l1_tendsto hI hI hg'.1 hi hu (ht.mono_left along_le)
    have hzero : Tendsto (fun n => l1 L (F n) (F n)) along (𝓝 0) := by
      simp only [l1,sub_self,norm_zero,integral_zero]
      exact tendsto_const_nhds
    exact near_slice_eq hg' (l1_zero_eq hg'.1 hi (tendsto_nhds_unique h hzero))
  · obtain ⟨σ,_,hσ⟩ := trace_subsequence hI hi ht
    filter_upwards [hp,hσ,ae_all_iff.mpr hs] with x hx hy hz
    have h := (physical_open hg).mem_nhds (show f x ∈ {u | Physical γ u} from hx)
    have he := ((entropy_smooth hg).continuousOn.continuousAt h).tendsto.comp hy
    exact le_of_tendsto ((he.sub (tendsto_const_nhds (x := entropy γ p))).abs)
      (Eventually.of_forall fun n => hz (σ n))

theorem slice_eq_closed {L : ℝ} {F : ℕ → Profile} {f : Profile}
    (hi : Integrable f (dx L)) (hF : ∀ n, Integrable (F n) (dx L))
    (ht : Tendsto (fun n => l1 L (F n) f) atTop (𝓝 0))
    {g : Profile} (h : ∀ n, SliceEq L (F n) g) : SliceEq L f g := by
  obtain ⟨σ,_,hσ⟩ := trace_subsequence hF hi ht
  have he : ∀ᵐ x ∂dx L, ∀ n, F n x = g x := ae_all_iff.mpr h
  filter_upwards [hσ,he] with x hx hx'
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr fun n => (hx' (σ n)).symm)

end Glass
