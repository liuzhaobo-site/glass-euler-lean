import ChargeLaw12
import ArcPaper12

-- Current TeX 423–437, 713–756. Adapted from BoxBack12, BackSeed12,
-- BackTrial12. Use a product with the actual input parameter space.
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology NNReal
namespace Glass.Reverse12.Weighted.RateMap
open Rank Layout Green12
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {γ H : ℝ}

-- The grid approximation is continuous in L¹ even before passage to the limit.
theorem grid_continuity {p : State} {V J A η ρ : ℝ} {Y : Path}
    (hg : 1 < γ) (hH : 0 < H) (hr : 0 < ρ)
    (h : TransportTrial γ H V J A η p Y) (hn : ∀ t ∈ Icc 0 H, Near 1 p ρ (Y t)) :
    TimeContinuous 1 H Y := by
  obtain ⟨_,ι,inst,M,q,c,R,sys,_,hac,_⟩ := h
  intro s hs
  refine ⟨(hn s hs).1,?_⟩
  have hu : ∀ᵐ x ∂dx 1, ContinuousOn (fun t => Y t x) (Icc 0 H) := by
    filter_upwards [hac] with x hx
    have ha := state_inverse_ac (u:=fun t => Y t x) hg (a:=0) (b:=H)
      (fun t ht => sys.physical t (by rwa [uIcc_of_le hH.le] at ht) x) hx
    simpa only [uIcc_of_le hH.le] using ha.continuousOn
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  unfold l1
  have ht : ∀ᶠ t in 𝓝[Icc 0 H] s, t ∈ Icc 0 H := self_mem_nhdsWithin
  have result := tendsto_integral_filter_of_dominated_convergence (μ := dx 1)
    (l:=𝓝[Icc 0 H] s) (F:=fun t x=> ‖Y t x-Y s x‖) (f:=fun _=> (0:ℝ)) (fun _=>ρ+ρ)
    (ht.mono fun t h => ((hn t h).1.sub (hn s hs).1).norm.aestronglyMeasurable)
    (by
      filter_upwards [ht] with t h
      filter_upwards [near_ae hr.le (hn t h),near_ae hr.le (hn s hs)] with x hx hy
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le_norm_sub_add_norm_sub _ p _).trans (add_le_add hx (by rwa [norm_sub_rev])))
    (integrable_const _) (by
      filter_upwards [hu] with x h
      simpa using ((h s hs).tendsto.sub (tendsto_const_nhds (x:=Y s x))).norm)
  simpa using result

theorem standalone (hg : 1 < γ) (hH : 2048 ≤ H) :
    ∃ ε s R L B C Q K₁ : ℝ, 0 < ε ∧ 0 < s ∧ 0 < R ∧ 0 < L ∧ 0 < B ∧ 0 < C ∧
    0 < Q ∧ 0 < K₁ ∧
    (∀ {b : ℝ}, 0 < b → b ≤ ε → ∀ {n k : ℕ → ℕ} {Y : ℕ → Path},
      Tendsto n atTop atTop → (∀ i, 0 < k i) →
      (∀ i, ∃ (c : ℝ) (u : Fin (n i+1) → ℝ × ℝ) (z : ℝ → ℝ),
        EndGrid γ b c R (4*b) H B L (meshWidth 0 ((n i+1)*k i)) 0 (n i) (n i+1) (k i)
          u (Y i) z) →
      ReverseConclusion γ H (Q*(4*b)) (Q*(4*b)^3) (K₁*(4*b)) (reference γ) Y) ∧
    ∀ {n : ℕ} {b c : ℝ}, 0 < n → 0 < b → b ≤ ε → 0 < c → √c ≤ s →
    ∀ᶠ k : ℕ in atTop, n+1 ≤ k ∧
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (T : Set U),
      IsCompact T ∧ Convex ℝ T ∧ T.Nonempty ∧
      ∀ {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X]
        (u : X → Fin (n+1) → ℝ × ℝ), Continuous u →
      (∀ x, (∑ i, pairLength (meanJumps (u x) i)) / (c*b) ≤ (√c*b^3)^2) →
      ∃ (move : X × ↥T → ↥T) (samples : X × ↥T → CellMeans n),
        Continuous move ∧ Continuous samples ∧
        (∀ x, ∃ v, move (x,v) = v) ∧
        ∀ x v, move (x,v) = v →
          ∃ Y z, samples (x,v) = midSamples n z ∧
            EndGrid γ b c R (4*b) H B L (meshWidth 0 ((n+1)*k)) 0 n (n+1) k
              (arcSamples (u x)) Y z ∧
            Budget 1 H (reference γ) (C*(4*b)) Y ∧
            EntropyBudget γ 1 H (reference γ) (C*(4*b)^3) Y := by
  obtain ⟨φ,hφ⟩ := exists_leaf_kernel
  let H₀ := smoothTransition
  have hc : IsCutProfile H₀ := smoothTransition_cut
  let E := 2*targetCoeff+1
  have hh : 0 ≤ H := by linarith
  have hhp : 0 < H := by linarith
  obtain ⟨ε₀,hε₀,bridge⟩ := box_bridge hg hc hφ hH
  obtain ⟨ε₁,J,hε₁,hJ,seed⟩ := seed_mesh hg hH hc hφ E
  obtain ⟨ε₂,L,B,K,α,hε₂,hL,hB,hK,hα,go⟩ := joint_gas hg hhp hc hJ
  obtain ⟨ε₃,R,hε₃,hR,six⟩ := sextic_fixed hg hhp hc
  obtain ⟨s,hs,hs',make⟩ := seed K α hK hα
  obtain ⟨C,hC,capCell⟩ := box_cell hc hφ
  obtain ⟨η,hη,charge⟩ := charge_law hg hH hc φ
  have href : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨δ,D,K',hδ,hD,_,finite⟩ := reverse_finite hg href hhp L hB.le
  obtain ⟨δ',Q,K₁,hδ',hQ,hK₁,lim⟩ := reverse_limit hg href hhp L hB.le
  refine ⟨min (min (min ε₀ ε₁) (min ε₂ ε₃)) (min η (min (1/4) ((min δ δ')/4))),
    s,R,L,B,D,Q,K₁,?_,hs,hR,hL,hB,hD,hQ,hK₁,?_,?_⟩
  · simp only [lt_min_iff]; exact ⟨⟨⟨hε₀,hε₁⟩,hε₂,hε₃⟩,hη,by norm_num,by positivity⟩
  · intro b hb hε n k Y hn hk hgrid
    simp only [le_min_iff] at hε
    have hn' : Tendsto (fun i => n i+1) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_succ (n i)) hn
    have hnk : Tendsto (fun i => (n i+1)*k i) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right _ (hk i)) hn'
    have hw : Tendsto (fun i => meshWidth 0 ((n i+1)*k i)) atTop (𝓝 0) := by
      simpa [meshWidth, Function.comp_def] using (tendsto_const_nhds (x := (1:ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop.comp hnk).const_mul_atTop (by norm_num : (0:ℝ)<8))
    refine lim (4*b) ⟨by positivity,by linarith [hε.2.2.2,min_le_right δ δ']⟩ hw hn'
      (e:=fun _=>0) (fun _=>le_rfl) tendsto_const_nhds ?_ ?_
    · intro i
      obtain ⟨_,_,_,_,_,hi,_⟩ := hgrid i
      exact hi
    intro i
    obtain ⟨_,_,_,_,_,_,ht,_⟩ := hgrid i
    exact ht
  intro n b c hn hb hb' hc' hsqrt
  simp only [le_min_iff] at hb'
  let σ := √c
  have hσ : σ ∈ Ioc (0:ℝ) s := ⟨Real.sqrt_pos.mpr hc',hsqrt⟩
  let m := n+1
  have hm : 0 < m := Nat.succ_pos n
  filter_upwards [charge hb hb'.2.1 hσ.1 hC n m hm] with k h
  obtain ⟨hk,hres,hw,law⟩ := h
  refine ⟨hk,?_⟩
  have hk₀ : 0 < k := by omega
  have hN : 0 < (n+1)*k := by positivity
  obtain ⟨r,hr⟩ := bridge b ⟨hb,hb'.1.1.1⟩ _ hN
  obtain ⟨d,⟨A⟩⟩ := Layout.available H m ((n+1)*k)
  let κ := Fin m ⊕ LaunchSlot H ((n+1)*k)
  let D₀ := Equiv.refl κ
  let T := box d κ (Tags ((n+1)*k)) H (8*b) r
  obtain ⟨hco,hcv,hne,hgo⟩ := hr A D₀
  refine ⟨_,inferInstance,inferInstance,T,hco,hcv,hne,?_⟩

  intro X _ _ _ u₀ hu₀ hu₁
  let _ : CompactSpace ↥T := isCompact_iff_compactSpace.mp hco
  let p : X × ↥T → ↥T := Prod.snd
  have hp : Continuous p := continuous_snd
  let u : X × ↥T → Fin (n+1) → ℝ × ℝ := arcSamples ∘ u₀ ∘ Prod.fst
  have hu : Continuous u := arc_continuous.comp (hu₀.comp continuous_fst)
  have hbase (v : X × ↥T) : (∑ i, meshInput k u c b v i) ≤ (σ*b^3)^2 := by
    rw [meshInput_total _ _ _ hk₀]
    simp only [u,Function.comp_apply,arc_step]
    exact hu₁ v.1
  obtain ⟨z,hz⟩ := schedule_exists
  let W := boxWeights hh hm z H₀ φ (principalIndex hm D₀) p u c b
  let P := boxPrincipal hh (principalIndex hm D₀) p
  obtain ⟨hW,hW₀,_⟩ := boxWeights_spec hh hm z hk₀ hc' hb hc hφ (principalIndex hm D₀) hp hu
  obtain ⟨move,star,hmove,hstar,hfixed⟩ := hgo (σ := σ) hp hW hW₀ hz ⟨hσ.1,hσ.2.trans hs'⟩ hres

  refine ⟨move,fun v => midSamples n (entropy γ ∘ star v),hmove,hstar n,?_,?_⟩
  · intro x
    exact Fixed12.compact_fixed hco hcv hne (fun v => move (x,v))
      (hmove.comp (continuous_const.prodMk continuous_id))
  intro x v₀ hm'
  let v := (x,v₀)
  have hseed : SeedMesh γ H b c J K α H₀ n m k (u v) (star v) := by
    obtain ⟨F,perm,he,g,ho,ht,ha,hd,hmass,hx,hp',h₀,h₁,h₂,h₃⟩ := hfixed v hm'
    have hbnd : bandsMass F.a F.d F.k H ≤ 8*b := by linarith only [hb,ht]
    rw [he]
    refine make A D₀ perm v hm hk₀ hc' hb hb'.1.1.2 hσ hp hu hz hw g ho hbnd ha hd hmass hx hp'
      h₀ h₁ h₂ h₃ ?_ (hbase v)
    have hP (j : Fin m) (t : ℝ) : F.d.X (D₀.symm (.inl j)) t = P v t (j.val+1) := by
      unfold P boxPrincipal
      rw [principalIndex_eq,hp']
    refine law (W := W v) A D₀ perm hm hz g ho ht ha hd hP h₀ h₁ h₂ h₃ (hW₀ v) ?_
    have hflow := g.path.flow hh (mesh_width_pos 0 hN) ho g.motion
    have hspeed := (ranked (plan A D₀) perm).shared g.targets.some hh g.mesh g.fine
      hc g.ordered g.waves hflow
    refine capCell hh hm hk hc' hb hp hu v perm (principalIndex hm D₀) hmass hx hspeed ?_ ?_
    · unfold bandsMass at ht
      linarith only [ht,hb'.2.2.1,F.d.nonneg_total (right_mem_Icc.mpr hh),
        F.k.nonneg_total (right_mem_Icc.mpr hh)]
    refine (hbase v).trans ?_
    have hs₁ := hσ.2.trans hs'
    have hb₁ : b ≤ 1 := by linarith only [hb'.2.2.1]
    have hs₀ := hσ.1
    exact pow_le_one₀ (by positivity)
      ((mul_le_of_le_one_right hs₀.le (pow_le_one₀ hb.le hb₁)).trans hs₁)
  
  obtain ⟨κ',ν,_,_,d',m',F,r',S,y,J',M,φ',z',P',W',σ',h,c₀,G,D',hstar',hσ',hf,ho,hbnd,
    hvel,hvel',hg₀,hr,hsmall,hbase',hseed'⟩ := hseed
  have hcontact := six hg₀.budget.strength hb'.1.2.2 hσ' hf ho hbnd hvel hvel' hg₀.centers hseed'
  obtain ⟨hi,ht,Z,q,V,he,hz'⟩ := go (u := u v) (c := c) (F := F) (R := R) hn hk₀ rfl
    hb'.1.2.1 hσ' hf ho hbnd hvel hvel' hg₀ hr hsmall hbase' hcontact
  obtain ⟨_,_,bounds⟩ := finite (4*b) ⟨by positivity,by linarith [hb'.2.2.2,min_le_left δ δ']⟩
  have he₀ : 0 ≤ reverseError (meshWidth 0 ((n+1)*k)) m 0 := by unfold reverseError; positivity
  obtain ⟨hnear,hent,_⟩ := bounds he₀ ht
  refine ⟨F.U,Z,?_,⟨q,V,hi,ht,he,hz'⟩,⟨grid_continuity hg hhp (by positivity) ht hnear,hnear⟩,hent⟩
  change midSamples n (entropy γ ∘ star v) = _
  rw [hstar']
  exact (gas_samples hg hn he).2

end Glass.Reverse12.Weighted.RateMap
