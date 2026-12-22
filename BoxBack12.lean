import SeedMesh12
import CellCap12
import BoxBridge12

/-! The auxiliary compact convex set is chosen before the forward
parameterization. Both its update and the entropy readout come from the
same reverse trial. The only reverse estimate imposed here is the
pointwise charge bound, on an actual fixed input with small base budget. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology NNReal
namespace Glass.Reverse12.Weighted.RateMap
open Rank Layout Green12
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

def ChargeLaw (γ H b σ E C : ℝ) (H₀ φ : ℝ → ℝ) (m N : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ] {L : ℕ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ}
    {F : MeshRun (Fin L) κ (Tags N) N 0 H} {W : Tags N → ℝ}
    (A : Fin L ≃ (Fin m × Tags N) ⊕ LaunchSlot H N)
    (D₀ : κ ≃ Fin m ⊕ LaunchSlot H N) (perm : Equiv.Perm (Fin L))
    (hm : 0 < m), Glass.Reverse12.Schedule z →
    Fixed γ (4*b) F H₀ φ (Equiv.refl _) (first D₀) (meshCenter N)
      (labels (second A) perm) (ranked (plan A D₀) perm) (designated A D₀ ∘ perm) →
    F.Observables γ → bandsMass F.a F.d F.k H ≤ 4*b →
    (∀ s l, |F.v s (la l)-1| ≤ 1/4) → (∀ s i, |F.v s (ld i)+1| ≤ 1/4) →
    (∀ j : Fin m, ∀ t, F.d.X (D₀.symm (.inl j)) t = P t (j.val+1)) →
    (∀ j : Fin m, F.d.X (D₀.symm (.inl j)) 0 = H/2+32*z (j.val+1)) →
    (∀ j : Fin m, F.d.m (D₀.symm (.inl j)) 0 = b/((j.val:ℝ)+1)^2) →
    (∀ q : Fin m × Tags N, F.a.m (perm.symm (A.symm (.inl q))) 0 =
      targetMass b σ (∑ i, W i) (W q.2) (meshCenter N q.2) z (q.1.val+1)) →
    (∀ q : Fin m × Tags N, ∃ t ∈ Icc 0 H,
      F.a.X (perm.symm (A.symm (.inl q))) t = meshCenter N q.2 ∧
      F.d.X (D₀.symm (.inl q.1)) t = meshCenter N q.2) →
    (∀ i, 0 ≤ W i) → (∀ i, W i ≤ cellFactor m 1 C * √(meshWidth 0 N)) →
    Charged m hm z P H₀ φ N F.a σ b E

variable {H γ : ℝ} {H₀ φ : ℝ → ℝ}

set_option maxHeartbeats 750000 in
theorem box_back (hg : 1 < γ) (hH : 2048 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (E : ℝ) :
    ∃ ε R₀ L B s C : ℝ, 0 < ε ∧ 0 < R₀ ∧ 0 < L ∧ 0 < B ∧ 0 < s ∧ s ≤ 1 ∧ 0 < C ∧
    ∀ {n m k : ℕ} {b σ R : ℝ}, 0 < n → 0 < m → n+1 ≤ k →
      meshWidth 0 ((n+1)*k) ≤ routeResolution H m →
      meshWidth 0 ((n+1)*k) ≤ 1/(m:ℝ) →
      0 < b → b ≤ ε → σ ∈ Ioc (0:ℝ) s → R₀ ≤ R →
      ChargeLaw γ H b σ E C H₀ φ m ((n+1)*k) →
      ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (T : Set U),
        IsCompact T ∧ Convex ℝ T ∧ T.Nonempty ∧
        ∀ {j : ℕ} {c : ℝ}, 0 < c →
        ∀ (y : Coupled n j c b T → Locations j n)
          (u : Coupled n j c b T → Fin (n+1) → ℝ × ℝ),
        Continuous u → (∀ v, y v = places v → (∑ r, meshInput k u c b v r) ≤ (σ*b^3)^2) →
        Nonempty (BackUpdate γ b c R (4*b) H B L (meshWidth 0 ((n+1)*k)) 0 n j m T y u) := by
  have hh : 0 ≤ H := by linarith
  obtain ⟨ε₀,hε₀,bridge⟩ := box_bridge hg hc hφ hH
  obtain ⟨ε₁,J,hε₁,hJ,seed⟩ := seed_mesh hg hH hc hφ E
  obtain ⟨ε₂,R₀,L,B,K,α,hε₂,hR₀,hL,hB,hK,hα,back⟩ :=
    back_of_seed hg (by linarith : 0 < H) hc hJ
  obtain ⟨s,hs,hs',make⟩ := seed K α hK hα
  obtain ⟨C,hC,capCell⟩ := box_cell hc hφ
  refine ⟨min (min ε₀ ε₁) (min ε₂ (1/4)),R₀,L,B,s,C,by positivity,hR₀,hL,hB,hs,hs',hC,?_⟩
  intro n m k b σ R hn hm hk hres hw hb hb' hσ hR law
  simp only [le_min_iff] at hb'
  have hk₀ : 0 < k := by omega
  have hN : 0 < (n+1)*k := by positivity
  obtain ⟨r,hr⟩ := bridge b ⟨hb,hb'.1.1⟩ _ hN
  obtain ⟨d,⟨A⟩⟩ := Layout.available H m ((n+1)*k)
  let κ := Fin m ⊕ LaunchSlot H ((n+1)*k)
  let D₀ := Equiv.refl κ
  let T := box d κ (Tags ((n+1)*k)) H (8*b) r
  obtain ⟨hco,hcv,hne,hgo⟩ := hr A D₀
  refine ⟨_,inferInstance,inferInstance,T,hco,hcv,hne,?_⟩
  intro j c hc' y u hu hbase
  let X := Coupled n j c b T
  have hcmp : IsCompact (trialDomain n (√c*b) (Relay12.blocks n j ×ˢ T)) :=
    (matching_ball n (by positivity : 0 < √c*b)).2.2.1.prod ((Relay12.blocks_geometry n j).1.prod hco)
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hcmp
  let p : X → T := aux
  have hp : Continuous p := continuous_subtype_val.snd.snd.subtype_mk _
  obtain ⟨z,hz⟩ := schedule_exists
  let W := boxWeights hh hm z H₀ φ (principalIndex hm D₀) p u c b
  let P := boxPrincipal hh (principalIndex hm D₀) p
  obtain ⟨hW,hW₀,_⟩ := boxWeights_spec hh hm z hk₀ hc' hb hc hφ (principalIndex hm D₀) hp hu
  obtain ⟨move,star,hmove,hstar,hfixed⟩ := hgo (σ := σ) hp hW hW₀ hz ⟨hσ.1,hσ.2.trans hs'⟩ hres
  suffices hseed : ∀ v, y v = places v → move v = aux v →
      SeedMesh γ H b c J K α H₀ n m k (u v) (star v) by
    obtain ⟨rev,_⟩ := back hn hk₀ hb'.2.1 hR y u move star hmove (hstar n) hseed
    exact ⟨rev⟩
  intro v hy hm'
  obtain ⟨F,perm,he,g,ho,ht,ha,hd,hmass,hx,hp',h₀,h₁,h₂,h₃⟩ := hfixed v hm'
  have hbnd : bandsMass F.a F.d F.k H ≤ 8*b := by linarith only [hb,ht]
  rw [he]
  refine make A D₀ perm v hm hk₀ hc' hb hb'.1.2 hσ hp hu hz hw g ho hbnd ha hd hmass hx hp'
    h₀ h₁ h₂ h₃ ?_ (hbase v hy)
  have hP (j : Fin m) (t : ℝ) : F.d.X (D₀.symm (.inl j)) t = P v t (j.val+1) := by
    unfold P boxPrincipal
    rw [principalIndex_eq,hp']
  refine law (W := W v) A D₀ perm hm hz g ho ht ha hd hP h₀ h₁ h₂ h₃ (hW₀ v) ?_
  have hflow := g.path.flow hh (mesh_width_pos 0 hN) ho g.motion
  have hspeed := (ranked (plan A D₀) perm).shared g.targets.some hh g.mesh g.fine
    hc g.ordered g.waves hflow
  refine capCell hh hm hk hc' hb hp hu v perm (principalIndex hm D₀) hmass hx hspeed ?_ ?_
  · unfold bandsMass at ht
    linarith only [ht,hb'.2.2,F.d.nonneg_total (right_mem_Icc.mpr hh),
      F.k.nonneg_total (right_mem_Icc.mpr hh)]
  refine (hbase v hy).trans ?_
  have hs₁ := hσ.2.trans hs'
  have hb₁ : b ≤ 1 := by linarith only [hb'.2.2]
  have hs₀ := hσ.1
  exact pow_le_one₀ (by positivity)
    ((mul_le_of_le_one_right hs₀.le (pow_le_one₀ hb.le hb₁)).trans hs₁)

end Glass.Reverse12.Weighted.RateMap
