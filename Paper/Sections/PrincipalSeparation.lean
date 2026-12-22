import Paper.Sections.PrincipalStarts
import Paper.Sections.PrincipalMotion
import Paper.Sections.RealizedHierarchy

/-! §§8.3, 9.1. Principal d separation from the actual speed law. -/
noncomputable section
open Set Real Filter MeasureTheory
open scoped Classical Topology
namespace Glass
variable {γ H : ℝ} {H₀ φ : ℝ → ℝ}

theorem principal_separation (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ}
      {φ : ℝ → ℝ} {S : Finset κ},
      F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      PrincipalTable F i S → (∀ a ∈ S, ∃ j u, i j u = a) → DyadicUnique i →
      PrincipalMotion γ F S →
      ∀ t ∈ Icc 0 H, ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
        (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t := by
  obtain ⟨η,_,_,_,hη,_,_,_,ht⟩ := total hg (show reference γ 1 = 0 from rfl) hH
  refine ⟨min (η/11) (1/264),by positivity,?_⟩
  intro b hb c hc κ ν _ _ L N n J tag F W r i y O φ S hv ha hp hcover huniq hmotion
  obtain ⟨hbη,hb₁⟩ := le_min_iff.mp hb.2
  have hb₀ := hb.1
  have h₀ := (hv.init.bounds ⟨hb.1.le,by linarith⟩ hc.2).2
  norm_num at h₀
  have hd := (MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk).1
  have hs := (ht (11*b) ⟨by positivity,by linarith⟩ hv.motion hd hv.eq h₀).1.bands
  exact (hmotion.edges hv.motion ha.mesh hs).separated hg hH (by linarith) hs.ta hs.tk
    ha.mesh.small (hp.starts hcover huniq)

end Glass
