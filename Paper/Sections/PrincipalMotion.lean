import Paper.Sections.PrincipalEdges

/-! §8.1 and §8.3. Specialize the spatial equation to the d family and
the complementary a and k labels. Only the singleton velocity law at
the actual left edge is needed from the principal trajectories. -/
noncomputable section
open Set MeasureTheory Real
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {H γ V : ℝ} {N n : ℕ} {F : MeshRun ι κ ν N n H} {S : Finset κ}
    {p : State} {c : ν → ℝ} {J : Finset ι} {O : Finset κ} {φ : ℝ → ℝ}

/-- Formula (8.1) for a singleton principal d group. -/
def PrincipalMotion (γ : ℝ) (F : MeshRun ι κ ν N n H) (S : Finset κ) : Prop :=
  ∀ i : S, ∀ᵐ t ∂volume.restrict (Icc 0 H),
    let u := F.U t (F.d.X i t - (meshWidth 0 N)^5)
    HasDerivAt (F.d.X i)
      (-acousticC γ (log (pressure γ u)) (entropy γ u) * chi γ (-(F.d.m i t))) t

private theorem principal_mix (q : Labels ι κ ν → ℝ) (R : Labels ι κ ν → GasMatrix)
    (e : Fin (Fintype.card κ) ≃ κ) (g : Fin (Fintype.card (ι ⊕ ν)) ≃ (ι ⊕ ν)) :
    mixR q R =
      mixR (fun i => q (ld (e i))) (fun i => R (ld (e i))) +
      mixR (fun i => q (Sum.elim la lk (g i))) (fun i => R (Sum.elim la lk (g i))) := by
  unfold mixR
  rw [e.sum_comp (fun i => q (ld i) • R (ld i)),
    g.sum_comp (fun i => q (Sum.elim la lk i) • R (Sum.elim la lk i))]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, la, ld, lk]
  ac_rfl

private theorem principal_edge
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hs : MeshAssignments F.a F.d F.k F.P c J O φ (meshWidth 0 N) F.τ F.y)
    (hb : TrialBand.BandBounds F.a F.d F.k V) {t : ℝ} (ht : t ∈ Icc 0 H)
    (i j : κ) (hgap : 2*(meshWidth 0 N)^5 ≤ F.d.X j t - F.d.X i t) :
    let Y := fun a => F.d.X a t - (meshWidth 0 N)^5
    let v := fun a => (-1)*waveModulus γ (-1) (F.U t (Y a)) (F.d.m a t) 0
    EdgeEvolution γ (-1) V (Y i) (Y j) (v i) (v j) (fun x =>
      bandDensity F.a.X F.a.m F.a.φ t x + bandDensity F.k.X F.k.m F.k.φ t x) := by
  intro Y v
  let e := (Fintype.equivFin κ).symm
  let g := (Fintype.equivFin (ι ⊕ ν)).symm
  let z : (ι ⊕ ν) → Labels ι κ ν := Sum.elim la lk
  let q := bandsQ F.a F.d F.k t
  have hR (s : ι ⊕ ν) : SpeedLabel γ V (F.R t (z s)) := by
    rcases s with l | r
    · exact Or.inr ⟨1,Or.inl rfl,_,Icc_subset_Icc_right
        ((F.a.before_total ht).trans hb.ta) (hm.left t ht l).1,(hm.left t ht l).2⟩
    exact Or.inl (hm.fixed t ht r).1
  refine ⟨Fintype.card κ,Fintype.card (ι ⊕ ν),Y i,(meshWidth 0 N)^5,φ,
    fun a => F.m t (ld (e a)),fun a => F.d.m (e a) t,fun a => F.d.X (e a) t,
    {e.symm i},fun a => q (z (g a)),fun a => F.R t (z (g a)),F.U t,F.d.m j t,0,0,
    le_rfl,hs.kernel,pow_pos hs.small.1 _,?_,fun a => F.d.pos (e a) t ht,?_,
    fun a => hR (g a),fun a => (bandsQ_spec F.a F.d F.k ht (z (g a))).1,
    fun a => (bandsQ_spec F.a F.d F.k ht (z (g a))).2.1,?_,?_,
    F.d.pos j t ht,by simp,?_,rfl⟩
  · exact fun a => Icc_subset_Icc_right ((F.d.before_total ht).trans hb.td)
      (hm.right t ht (e a)).1
  · intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    simp only [e.apply_symm_apply,Y]
    exact ⟨le_rfl,by linarith only [hgap]⟩
  · intro x
    rw [g.sum_comp (fun i => q (z i) x),Fintype.sum_sum_type]
    rfl
  · intro x
    have hsp := hm.spatial t ht x
    rw [principal_mix _ _ e g] at hsp
    have hq (a : κ) : bandsQ F.a F.d F.k t (ld a) x =
        F.d.m a t * leafShape φ ((meshWidth 0 N)^5) (x - F.d.X a t) := by
      rw [← (hs.right a).2]
      rfl
    simp only [hq,fun a => (hm.right t ht a).2] at hsp
    simpa only [speedMix,neg_neg] using hsp
  · simp only [v,Finset.sum_singleton,e.apply_symm_apply]

theorem PrincipalMotion.edges (he : PrincipalMotion γ F S)
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hs : MeshAssignments F.a F.d F.k F.P c J O φ (meshWidth 0 N) F.τ F.y)
    (hb : TrialBand.BandBounds F.a F.d F.k V) : PrincipalEdges γ F S V := by
  intro i j _
  filter_upwards [he i,he j,(hs.right i).1,(hs.right j).1,
    ae_restrict_mem measurableSet_Icc] with t hi hj hbi hbj ht
  intro hgap
  let v (l : κ) := (-1)*waveModulus γ (-1)
    (F.U t (F.d.X l t - (meshWidth 0 N)^5)) (F.d.m l t) 0
  have hvi : HasDerivAt (F.d.X i) (v i) t := by
    simpa only [v,waveModulus,neg_zero,exp_zero,mul_one,one_mul,neg_mul] using hi
  have hvj : HasDerivAt (F.d.X j) (v j) t := by
    simpa only [v,waveModulus,neg_zero,exp_zero,mul_one,one_mul,neg_mul] using hj
  refine ⟨v i,v j,hvi,hvj,?_,?_,principal_edge hm hs hb ht i j hgap⟩
  · obtain ⟨u,hu,hu'⟩ := hbi
    rw [hvi.unique hu']
    exact abs_le.mpr (by constructor <;> linarith only [(abs_lt.mp hu).1,(abs_lt.mp hu).2])
  · obtain ⟨u,hu,hu'⟩ := hbj
    rw [hvj.unique hu']
    exact abs_le.mpr (by constructor <;> linarith only [(abs_lt.mp hu).1,(abs_lt.mp hu).2])

end Glass
