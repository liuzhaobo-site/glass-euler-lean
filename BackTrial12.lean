import BackFixed12
import JointParam12

/-! Use exactly one reverse path at each common fixed point. An entropy
representative on the line may be chosen separately there, because its
middle averages agree with the continuous trial averages everywhere. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Green12
open Reverse12 Reverse12.Weighted Reverse12.Weighted.RateMap
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ b c R V H B L w e : ℝ} {n j N k : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}

def EndGrid (γ b c R V H B L w e : ℝ) (n N k : ℕ)
    (u : Fin (n+1) → ℝ × ℝ) (Y : Path) (z : ℝ → ℝ) :=
  ∃ q v : ℝ, SliceEq 1 (Y 0) (const (reference γ)) ∧
    TransportTrial γ H V L (B*V) (reverseError w N e) (reference γ) Y ∧
    SliceEq 1 (Y H) (fun t => gasState γ q v (z t)) ∧
    Differentiable ℝ z ∧ Antitone z ∧
    eVariationOn z univ ≤ ENNReal.ofReal (R*b^6) ∧
    ∀ i : Fin (10*(n+1)*k), ∀ t ∈ meshCell n k i.val, t ∈ Set.Ioo 0 1 →
      meshWeights k c b (meanJumps u) i / meshWidth n k ≤ -deriv z t

omit [NormedSpace ℝ E] in
theorem back_of_end_grid (hg : 1 < γ) (hn : 0 < n) (hk : 0 < k)
    (y : Coupled n j c b A → Locations j n)
    (u : Coupled n j c b A → Fin (n+1) → ℝ × ℝ)
    (move : Coupled n j c b A → A) (star : Coupled n j c b A → Profile)
    (hm : Continuous move)
    (hs : Continuous (fun x => midSamples n (entropy γ ∘ star x)))
    (h : ∀ x, y x = places x → move x = aux x → ∃ (Y : Path) (z : ℝ → ℝ), star x = Y H ∧
      EndGrid γ b c R V H B L w e n N k (u x) Y z) :
    ∃ rev : BackUpdate γ b c R V H B L w e n j N A y u,
      rev.move = move ∧ rev.k = k ∧
      ∀ x, midSamples n (rev.z x) = midSamples n (entropy γ ∘ star x) := by
  have choice (x) : ∃ z : ℝ → ℝ,
      midSamples n z = midSamples n (entropy γ ∘ star x) ∧
      (y x = places x → move x = aux x → ∃ Y, EndGrid γ b c R V H B L w e n N k (u x) Y z) := by
    by_cases hs : y x = places x ∧ move x = aux x
    · obtain ⟨Y,z,he,hz⟩ := h x hs.1 hs.2
      refine ⟨z,?_,fun _ _ => ⟨Y,hz⟩⟩
      obtain ⟨q,v,_,_,ht,_⟩ := hz
      rw [he]
      exact (gas_samples hg hn ht).2.symm
    exact ⟨entropy γ ∘ star x,rfl,fun h₁ h₂ => False.elim (hs ⟨h₁,h₂⟩)⟩
  choose z he hz using choice
  have hc : Continuous (fun x => midSamples n (z x)) := by
    rw [show (fun x => midSamples n (z x)) = _ from funext he]
    exact hs
  exact ⟨⟨move,hm,z,hc,k,hk,hz⟩,rfl,rfl,he⟩

variable {H₀ : ℝ → ℝ} {C K a : ℝ}

/-- Everything below is about one and the same run, obtained AFTER the
common fixed point. Label renaming, routing and the auxiliary schedule
are allowed to depend on that point. -/
def BackMesh (γ H b c R C K a : ℝ) (H₀ : ℝ → ℝ) (n N k : ℕ)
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
    (∑ i, F.k.m (r i) H) ≤ R*b^6

theorem back_grid (hg : 1 < γ) (hh : 0 < H) (hc : IsCutProfile H₀) (hC : 0 < C) :
    ∃ ε L B K a : ℝ, 0 < ε ∧ 0 < L ∧ 0 < B ∧ 0 < K ∧ 0 < a ∧
    ∀ {E : Type} [NormedAddCommGroup E] {A : Set E}
      {n j N k : ℕ} {b c R : ℝ},
    0 < n → 0 < k → b ≤ ε →
    ∀ (y : Coupled n j c b A → Locations j n)
      (u : Coupled n j c b A → Fin (n+1) → ℝ × ℝ)
      (move : Coupled n j c b A → A) (star : Coupled n j c b A → Profile),
    Continuous move → Continuous (fun x => midSamples n (entropy γ ∘ star x)) →
    (∀ x, y x = places x → move x = aux x → BackMesh γ H b c R C K a H₀ n N k (u x) (star x)) →
    ∃ rev : BackUpdate γ b c R (4*b) H B L (meshWidth 0 ((n+1)*k)) 0 n j N A y u,
      rev.move = move ∧ rev.k = k ∧
      ∀ x, midSamples n (rev.z x) = midSamples n (entropy γ ∘ star x) := by
  obtain ⟨ε,L,B,K,a,hε,hL,hB,hK,ha,go⟩ := joint_gas hg hh hc hC
  refine ⟨ε,L,B,K,a,hε,hL,hB,hK,ha,?_⟩
  intro E _ A n j N k b c R hn hk hb y u move star hm hs h
  refine back_of_end_grid hg hn hk y u move star hm hs ?_
  intro x hx hv
  obtain ⟨κ,ν,_,_,d,m,F,r,S,p,J,M,φ,z,P,W,σ,h,c₀,G,D,hstar,hσ,hf,ho,hbnd,
    hvel,hvel',hg₀,hr,hsmall,hbase,hcontact⟩ := h x hx hv
  obtain ⟨hi,ht,Z,q,v,he,hz⟩ := go (u := u x) (c := c) (F := F) (R := R) hn hk rfl hb hσ hf ho hbnd
    hvel hvel' hg₀ hr hsmall hbase hcontact
  exact ⟨F.U,Z,hstar,q,v,hi,ht,he,hz⟩

end Glass.Green12
