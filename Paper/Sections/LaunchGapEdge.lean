import Paper.Sections.FieldEvolution
import Paper.Sections.LaunchGapTime

/-! §8.3. The d comparisons use the left edge for principal labels and
the centre for ordinary ones. Only a principal label at the left end
of an ordered comparison contributes a full same-family shape. -/
noncomputable section
open Set MeasureTheory Real
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {p : State} {c : ν → ℝ} {J : Finset (Fin L)} {O : Finset κ} {φ : ℝ → ℝ}

def launchEdge (F : MeshRun (Fin L) κ ν N n H) (S : Finset κ) (i : κ) (t : ℝ) :=
  F.d.X i t - if i ∈ S then (meshWidth 0 N)^5 else 0

def launchVelocity (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (S : Finset κ) (i : κ) (t : ℝ) :=
  (-1)*waveModulus γ (-1) (F.U t (launchEdge F S i t)) (if i ∈ S then F.d.m i t else 0) 0

theorem launch_edge_evolution
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hs : MeshAssignments F.a F.d F.k F.P c J O φ (meshWidth 0 N) F.τ F.y)
    (hb : TrialBand.BandBounds F.a F.d F.k V) {t : ℝ} (ht : t ∈ Icc 0 H)
    (i j : κ) (hgap : 2*(meshWidth 0 N)^5 ≤ launchEdge F S j t - launchEdge F S i t) :
    EdgeEvolution γ (-1) V (launchEdge F S i t) (launchEdge F S j t)
      (launchVelocity γ F S i t) (launchVelocity γ F S j t) (fun x =>
        bandDensity F.a.X F.a.m F.a.φ t x + bandDensity F.k.X F.k.m F.k.φ t x) := by
  let e := (Fintype.equivFin κ).symm
  let g := (Fintype.equivFin (Fin L ⊕ ν)).symm
  let z : (Fin L ⊕ ν) → Labels (Fin L) κ ν := Sum.elim la lk
  let q := bandsQ F.a F.d F.k t
  have hR (s : Fin L ⊕ ν) : SpeedLabel γ V (F.R t (z s)) := by
    rcases s with l | r
    · exact Or.inr ⟨1,Or.inl rfl,_,Icc_subset_Icc_right
        ((F.a.before_total ht).trans hb.ta) (hm.left t ht l).1,(hm.left t ht l).2⟩
    exact Or.inl (hm.fixed t ht r).1
  refine ⟨Fintype.card κ,Fintype.card (Fin L ⊕ ν),launchEdge F S i t,(meshWidth 0 N)^5,φ,
    fun a => F.m t (ld (e a)),fun a => F.d.m (e a) t,fun a => F.d.X (e a) t,
    if i ∈ S then {e.symm i} else ∅,fun a => q (z (g a)),fun a => F.R t (z (g a)),
    F.U t,if j ∈ S then F.d.m j t else 0,0,0,
    le_rfl,hs.kernel,pow_pos hs.small.1 _,?_,fun a => F.d.pos (e a) t ht,?_,
    fun a => hR (g a),fun a => (bandsQ_spec F.a F.d F.k ht (z (g a))).1,
    fun a => (bandsQ_spec F.a F.d F.k ht (z (g a))).2.1,?_,?_,
    by split; exact F.d.pos j t ht; exact le_rfl,by simp,?_,rfl⟩
  · exact fun a => Icc_subset_Icc_right ((F.d.before_total ht).trans hb.td)
      (hm.right t ht (e a)).1
  · intro a ha
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi,Finset.mem_singleton] at ha
      subst a
      simp only [e.apply_symm_apply,launchEdge,ite_eq_left hi] at hgap ⊢
      exact ⟨le_rfl,by linarith only [hgap]⟩
    simp [hi] at ha
  · intro x
    rw [g.sum_comp (fun i => q (z i) x),Fintype.sum_sum_type]
    rfl
  · intro x
    have hsp := hm.spatial t ht x
    have he : mixR (fun a => q a x) (F.R t) =
        mixR (fun a => q (ld (e a)) x) (fun a => F.R t (ld (e a))) +
        mixR (fun a => q (z (g a)) x) (fun a => F.R t (z (g a))) := by
      unfold mixR
      rw [e.sum_comp (fun a => q (ld a) x • F.R t (ld a)),
        g.sum_comp (fun a => q (z a) x • F.R t (z a))]
      simp only [Fintype.sum_sum_type,z,Sum.elim_inl,Sum.elim_inr,la,ld,lk]
      ac_rfl
    unfold q at he
    rw [he] at hsp
    have hq (a : κ) : bandsQ F.a F.d F.k t (ld a) x =
        F.d.m a t * leafShape φ ((meshWidth 0 N)^5) (x - F.d.X a t) := by
      rw [← (hs.right a).2]
      rfl
    simp only [hq,fun a => (hm.right t ht a).2] at hsp
    simpa only [speedMix,neg_neg] using hsp
  · by_cases hi : i ∈ S <;> simp [launchVelocity,hi]

end Glass
