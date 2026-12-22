import Sextic12
import BackTrial12
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Green12
open Reverse12 Reverse12.Weighted Reverse12.Weighted.RateMap
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ b c R V H B L w e : ℝ} {n j N k : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}

variable {H₀ : ℝ → ℝ} {C K a : ℝ}

/-- Everything below is about one and the same run, obtained AFTER the
common fixed point. Label renaming, routing and the auxiliary schedule
are allowed to depend on that point. -/
def SeedMesh (γ H b c C K a : ℝ) (H₀ : ℝ → ℝ) (n N k : ℕ)
    (u : Fin (n+1) → ℝ × ℝ) (star : Profile) : Prop :=
  ∃ (κ ν : Type) (_ : Fintype κ) (_ : Fintype ν) (d m : ℕ)
    (F : MeshRun (Fin d) κ ν ((n+1)*k) m H) (r : Fin (10*((n+1)*k)) ≃ ν)
    (S : Finset κ) (p : ν → ℝ) (J : Finset (Fin d)) (M : Reverse12.Weighted.Schedule H ((n+1)*k) S J)
    (φ : ℝ → ℝ) (z : ℕ → ℝ) (P : ℝ → ℕ → ℝ) (W : Fin (10*((n+1)*k)) → ℝ)
    (σ h c₀ G : ℝ) (D : Fin d → κ → ℝ),
    star = F.U H ∧ σ ≤ 1 ∧ Fixed γ (4*b) F H₀ φ r S p J M D ∧
    F.Observables γ ∧ bandsMass F.a F.d F.k H ≤ 8*b ∧
    (∀ s ∈ Ico 0 H, ∀ l, F.v s (la l) ∈ Icc (1/2:ℝ) (3/2)) ∧
    (∀ s ∈ Ico 0 H, ∀ i, F.v s (ld i) ∈ Icc (-3/2:ℝ) (-1/2)) ∧
    AssignedGrid γ F H₀ φ r p N z P W b σ C K a h c₀ G ∧
    Routed F J S N P ∧ (1+C)*σ*(amountCoeff γ h c₀ G)⁻¹ ≤ 1 ∧
    (∀ i : Fin (10*(n+1)*k), meshWeights k c b (meanJumps u) i ≤ W
      (i.cast (Nat.mul_assoc _ _ _))) ∧
    (∑ l ∈ Jᶜ, F.a.m l 0) ≤ 2*4^8*(σ*b^3)

theorem back_of_seed (hg : 1 < γ) (hh : 0 < H) (hc : IsCutProfile H₀) (hC : 0 < C) :
    ∃ ε R₀ L B K a : ℝ, 0 < ε ∧ 0 < R₀ ∧ 0 < L ∧ 0 < B ∧ 0 < K ∧ 0 < a ∧
    ∀ {E : Type} [NormedAddCommGroup E] {A : Set E}
      {n j N k : ℕ} {b c R : ℝ},
    0 < n → 0 < k → b ≤ ε → R₀ ≤ R →
    ∀ (y : Coupled n j c b A → Locations j n)
      (u : Coupled n j c b A → Fin (n+1) → ℝ × ℝ)
      (move : Coupled n j c b A → A) (star : Coupled n j c b A → Profile),
    Continuous move → Continuous (fun x => midSamples n (entropy γ ∘ star x)) →
    (∀ x, y x = places x → move x = aux x → SeedMesh γ H b c C K a H₀ n N k (u x) (star x)) →
    ∃ rev : BackUpdate γ b c R (4*b) H B L (meshWidth 0 ((n+1)*k)) 0 n j N A y u,
      rev.move = move ∧ rev.k = k ∧
      ∀ x, midSamples n (rev.z x) = midSamples n (entropy γ ∘ star x) := by
  obtain ⟨ε₀,R₀,hε₀,hR₀,six⟩ := sextic_fixed hg hh hc
  obtain ⟨ε,L,B,K,a,hε,hL,hB,hK,ha,go⟩ := back_grid hg hh hc hC
  refine ⟨min ε₀ ε,R₀,L,B,K,a,by positivity,hR₀,hL,hB,hK,ha,?_⟩
  intro E _ A n j N k b c R hn hk hb hR y u move star hm hs h
  refine go hn hk (hb.trans (min_le_right _ _)) y u move star hm hs ?_
  intro x hx hv
  obtain ⟨κ,ν,_,_,d,m,F,r,S,p,J,M,φ,z,P,W,σ,h,c₀,G,D,hstar,hσ,hf,ho,hbnd,
    hvel,hvel',hg₀,hr,hsmall,hbase,hseed⟩ := h x hx hv
  refine ⟨κ,ν,_,_,d,m,F,r,S,p,J,M,φ,z,P,W,σ,h,c₀,G,D,hstar,hσ,hf,ho,hbnd,
    hvel,hvel',hg₀,hr,hsmall,hbase,?_⟩
  exact (six hg₀.budget.strength (hb.trans (min_le_left _ _)) hσ hf ho hbnd hvel hvel'
    hg₀.centers hseed).trans (mul_le_mul_of_nonneg_right hR (by positivity))

end Glass.Green12
