import Next.GasVelocity
import Next.TubeDiagonal
import Next.AcousticSolves

open Real Filter Set
open scoped Topology
namespace Glass.Tilt
variable {γ a M : ℝ} {S : ℝ → ℝ}

theorem validArgs_near (hg : 1 < γ) (hs : ContDiff ℝ 2 S)
    (i : Bool) {p : Args} (hp : validArgs γ a S i p) :
    ∀ᶠ x in 𝓝 p, validArgs γ a S i x := by
  have hlt : ∀ᶠ x : Args in 𝓝 p,
      if i then x.2.2 < x.2.1 else x.2.1 < x.2.2 := by
    cases i
    · exact continuous_snd.fst.continuousAt.eventually_lt continuous_snd.snd.continuousAt hp.1
    · exact continuous_snd.snd.continuousAt.eventually_lt continuous_snd.fst.continuousAt hp.1
  have hv : 0 < (gasVelocity γ a S i p).1 := one_div_pos.mpr hp.2
  have ht := ((gasVelocity_reg hg hs i hp).continuousAt.fst).eventually
    (lt_mem_nhds hv)
  filter_upwards [hlt,ht] with x hx hy
  exact ⟨hx,one_div_pos.mp hy⟩

theorem classical_gas (hg : 1 < γ) (hs : ContDiff ℝ 2 S)
    (K : Bool → Set Args) (hK : ∀ i, IsCompact (K i))
    (hu : ∀ i x, x ∈ K i → validArgs γ a S i x) (hm : 1 ≤ M) :
    ∃ h C : ℝ, 0 < h ∧ 0 < C ∧ ∀ w : Bool → ℝ → ℝ,
      (∀ i, ContDiff ℝ 1 (w i)) → (∀ i, UniformContinuous (fderiv ℝ (w i))) →
      (∃ B : ℝ, ∀ i x, |w i x| ≤ B) → (∀ i x, ‖fderiv ℝ (w i) x‖ ≤ M-1) →
      ∃ z : Bool → ℝ × ℝ → ℝ, (∀ i x, z i (0,x) = w i x) ∧
        (∀ p : Plane, p.1 ∈ Ioo (-h) h →
          ∀ i, ContDiffAt ℝ 1 (z i) p ∧ |z i p - w i p.2| ≤ C*|p.1|) ∧
        ∀ (b : ℝ) (p : Plane), (localTilt a b p).1 ∈ Ioo (-h) h →
          (∀ i, (p.2,w i p.2,w (!i) p.2) ∈ K i) →
          SolvesAt γ (fun x => gasState γ (localQ γ a b S z x) (localV a b z x) (S x.2)) (p.2,p.1) := by
  obtain ⟨h,C,hh,hC,H⟩ := tube_diagonal K (validArgs γ a S) hK
    (fun i x hx => validArgs_near hg hs i (hu i x hx))
    (fun i _ => gasVelocity_reg hg hs i) hm
  refine ⟨h,C,hh,hC,?_⟩
  intro w hw hu' hb hd
  obtain ⟨z,hz,hp⟩ := H w hw hu' hb hd
  refine ⟨z,hz,fun p ht i => ⟨(hp p ht).1 i,(hp p ht).2.1 i⟩,?_⟩
  intro b p ht hk
  have hS : ContDiffAt ℝ 1 S p.2 := (show ContDiff ℝ 1 S from hs.of_le (by norm_num)).contDiffAt
  obtain ⟨hv,he⟩ := (hp _ ht).2.2 hk
  obtain ⟨hq,hu'',ha⟩ := gas_reconstruction (p := p) hg hS hv he
  exact ha.solves hg hq hu'' hS

end Glass.Tilt

