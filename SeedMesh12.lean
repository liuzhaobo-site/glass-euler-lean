import GridBudget12
import BackSeed12
import CellRun12

/-! Reduce the common fixed point to the actual label equations and
the pointwise charging estimate. The grid coefficient is chosen before
the cut threshold and both are independent of the trial dimensions. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology NNReal
namespace Glass.Reverse12.Weighted.RateMap
open Rank Layout Green12
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ : ℝ} {H₀ φ : ℝ → ℝ}

set_option maxHeartbeats 500000 in
theorem seed_mesh (hg : 1 < γ) (hH : 2048 ≤ H) (hcut : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (E : ℝ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ K α : ℝ, 0 < K → 0 < α → ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
    ∀ {X κ : Type} [TopologicalSpace X] [Fintype κ]
      {L n k m : ℕ} {b c σ : ℝ} {R : ℝ≥0} {z : ℕ → ℝ}
      {p : X → ↥(box L κ (Tags ((n+1)*k)) H (8*b) R)}
      {u : X → Fin (n+1) → ℝ × ℝ}
      {F : MeshRun (Fin L) κ (Tags ((n+1)*k)) ((n+1)*k) 0 H},
      ∀ (A : Fin L ≃ (Fin m × Tags ((n+1)*k)) ⊕ LaunchSlot H ((n+1)*k))
        (D₀ : κ ≃ Fin m ⊕ LaunchSlot H ((n+1)*k)) (perm : Equiv.Perm (Fin L)) (v : X)
        (hm : 0 < m), 0 < k → 0 < c → 0 < b → b ≤ ε → σ ∈ Ioc (0:ℝ) s →
      Continuous p → Continuous u → Glass.Reverse12.Schedule z →
      meshWidth 0 ((n+1)*k) ≤ 1/(m:ℝ) →
      let hh : 0 ≤ H := by linarith
      let W := boxWeights hh hm z H₀ φ (principalIndex hm D₀) p u c b v
      let P := boxPrincipal hh (principalIndex hm D₀) p v
      Fixed γ (4*b) F H₀ φ (Equiv.refl _) (first D₀) (meshCenter ((n+1)*k))
        (labels (second A) perm) (ranked (plan A D₀) perm) (designated A D₀ ∘ perm) →
      F.Observables γ → bandsMass F.a F.d F.k H ≤ 8*b →
      (∀ s l, |F.v s (la l)-1| ≤ 1/4) → (∀ s i, |F.v s (ld i)+1| ≤ 1/4) →
      (∀ t ∈ Icc 0 H, ∀ j, boxMass hh p v t (perm j) = F.a.m j t) →
      (∀ t ∈ Icc 0 H, ∀ j, boxLeft hh p v t (perm j) = F.a.X j t) →
      (∀ t j, F.d.X j t = (readBox hh p v t).1.2 j) →
      (∀ j : Fin m, F.d.X (D₀.symm (.inl j)) 0 = H/2+32*z (j.val+1)) →
      (∀ j : Fin m, F.d.m (D₀.symm (.inl j)) 0 = b/((j.val:ℝ)+1)^2) →
      (∀ q : Fin m × Tags ((n+1)*k), F.a.m (perm.symm (A.symm (.inl q))) 0 =
        targetMass b σ (∑ i, W i) (W q.2) (meshCenter ((n+1)*k) q.2) z (q.1.val+1)) →
      (∀ q : Fin m × Tags ((n+1)*k), ∃ t ∈ Icc 0 H,
        F.a.X (perm.symm (A.symm (.inl q))) t = meshCenter ((n+1)*k) q.2 ∧
        F.d.X (D₀.symm (.inl q.1)) t = meshCenter ((n+1)*k) q.2) →
      Charged m hm z P H₀ φ ((n+1)*k) F.a σ b E →
      (∑ r, meshInput k u c b v r) ≤ (σ*b^3)^2 →
      SeedMesh γ H b c C K α H₀ n m k (u v) (F.U H) := by
  obtain ⟨ε,A₀,hε,hA₀,cells⟩ := fixed_cells hg hH hcut
  obtain ⟨J,hJ,cost⟩ := box_charge hcut hφ
  let C := 1+J*(E^2+1)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨ε,C,hε,hC,?_⟩
  intro K α hK hα
  let h := stateMatrix γ (reference γ) 0 0
  let Q := (1+C)*(amountCoeff γ h A₀ 1)⁻¹
  have hq : 0 < amountCoeff γ h A₀ 1 := amountCoeff_pos hg (exp_pos _) hA₀ _
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨min 1 (min (1/Q) ((α/2)/(K*800^8*Q))),by positivity,min_le_left _ _,?_⟩
  intro X κ _ _ L n k m b c σ R z p u F A D₀ perm v hm hk hc hb hb' hσ hp hu hz hw hh W P
    f ho hbnd ha hd hmass hx hy h₀ h₁ h₂ h₃ hcharged hbase
  have hN : 0 < (n+1)*k := by positivity
  have hP (j : Fin m) (t : ℝ) : F.d.X (D₀.symm (.inl j)) t = P t (j.val+1) := by
    unfold P boxPrincipal
    rw [principalIndex_eq,hy]
  have hW : ∀ j, 0 ≤ W j :=
    (boxWeights_spec hh hm z hk hc hb hcut hφ (principalIndex hm D₀) hp hu).2.1 v
  obtain ⟨hmark,hroute,hseed⟩ := routed_seed A D₀ perm hm hN hb hσ.1 hW hz f.plan hP h₀ h₁ h₂ h₃
  have hcell := cells hb hb' f ho hbnd ha hd (fun _ => rfl) hz hm hw hmark
  have hflow := f.path.flow hh (mesh_width_pos 0 hN) ho f.motion
  have hspeed := (ranked (plan A D₀) perm).shared f.targets.some hh f.mesh f.fine
    hcut f.ordered f.waves hflow
  have hcost : (∑ j, W j) ≤ C*(σ*b^3)^2 := cost hh hm hk hc hb hp hu v perm
    (principalIndex hm D₀) hmass hx hspeed hcharged hbase
  have hc₁ : σ ≤ 1 := hσ.2.trans (min_le_left _ _)
  have hq₁ : σ*Q ≤ 1 := (le_div_iff₀ hQ).mp
    ((hσ.2.trans (min_le_right _ _)).trans (min_le_left _ _))
  have hq₂ : σ*(K*800^8*Q) ≤ α/2 := (le_div_iff₀ (by positivity)).mp
    ((hσ.2.trans (min_le_right _ _)).trans (min_le_right _ _))
  have hbudget : Bounds b σ (∑ j, W j) C K (amountCoeff γ h A₀ 1)⁻¹ α
      (meshWidth 0 ((n+1)*k)) :=
    ⟨mesh_width_pos 0 hN,hb,hσ.1,Finset.sum_nonneg fun _ _ => hW _,hC.le,hK.le,hcost,
      (mul_comm _ σ).trans_le hq₂⟩
  have hv (s) (_ : s ∈ Ico 0 H) (l) : F.v s (la l) ∈ Icc (1/2:ℝ) (3/2) := by
    constructor <;> linarith only [abs_le.mp (ha s l)]
  have hi (s) (_ : s ∈ Ico 0 H) (i) : F.v s (ld i) ∈ Icc (-3/2:ℝ) (-1/2) := by
    constructor <;> linarith only [abs_le.mp (hd s i)]
  obtain ⟨hgrid,hbt⟩ := box_assigned (Z := z) hh hm hk hc hcut hp hu perm
    (principalIndex hm D₀) v f ho hv hmass hx hbudget hcell
  refine ⟨κ,Tags ((n+1)*k),inferInstance,inferInstance,L,0,F,Equiv.refl _,first D₀,
    meshCenter ((n+1)*k),labels (second A) perm,ranked (plan A D₀) perm,φ,z,P,W,σ,h,A₀,1,
    designated A D₀ ∘ perm,rfl,hc₁,f,ho,hbnd,hv,hi,hgrid,hroute,?_,hbt,hseed⟩
  rw [mul_comm (1+C) σ,mul_assoc]
  exact hq₁

end Glass.Reverse12.Weighted.RateMap
