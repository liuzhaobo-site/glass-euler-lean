import Signed12
import Paper.Sections.WaveSplit
import Paper.Sections.LaunchGap
import Paper.Sections.LaunchGrid

/-! Equation (8.9) for the actual paired rows. For each fixed observation
time and interval select every active ordinary label meeting that interval.
One launch can send mass into at most one of those labels. The kd and
designated parts of the d inputs have a favourable sign. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ} {p : State}

section Motion

theorem window_edge_evolution
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hs : Shapes F.a F.d F.k c φ (meshWidth 0 N))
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


theorem window_separated (hl : LaunchMotion γ F S τ) (hg : 1 < γ)
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (ha : Shapes F.a F.d F.k y φ (meshWidth 0 N))
    (hp : PrincipalMotion γ F S) (hf : ∀ᵐ t ∂dx H, CenterFlow F t)
    (hb : TrialBand.BandBounds F.a F.d F.k V) (hv : V ≤ 1/24)
    {s : ℝ} (hs : s ∈ Icc 0 H) (i j : κ) (hi : i ∈ S ∨ τ i ≤ s) (hj : j ∈ S ∨ τ j ≤ s)
    (hd : meshWidth 0 N - (meshWidth 0 N)^5 ≤ |launchEdge F S i s - launchEdge F S j s|) :
    ∀ t ∈ Icc s H, |launchEdge F S i s - launchEdge F S j s| / 2 ≤
        |launchEdge F S i t - launchEdge F S j t| := by
  let w := meshWidth 0 N
  have hw : 0 < w := ha.small.1
  have hsmall : w^5 ≤ w*(1/16)^4 := by
    rw [show w^5 = w*w^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le ha.small.2 4) hw.le
  let X := launchEdge F S
  have hsub : Icc s H ⊆ Icc 0 H := Icc_subset_Icc_left hs.1
  have hder (l : κ) (h : l ∈ S ∨ τ l ≤ s) : ∀ᵐ t ∂volume.restrict (Icc s H),
      HasDerivAt (X l) (launchVelocity γ F S l t) t ∧ |launchVelocity γ F S l t| ≤ 3/2 := by
    filter_upwards [hl.derivative hp hf hs l h,
      ae_restrict_of_ae_restrict_of_subset hsub (ha.right l).1] with t ht hv'
    refine ⟨ht.sub_const (if l ∈ S then w^5 else 0),?_⟩
    obtain ⟨u,hu,hu'⟩ := hv'
    rw [ht.unique hu']
    exact abs_le.mpr (by constructor <;> linarith only [(abs_lt.mp hu).1,(abs_lt.mp hu).2])
  have hlip (l : κ) : LipschitzOnWith (F.d.A l) (X l) (Icc 0 H) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simpa only [X,launchEdge,Real.dist_eq,sub_sub_sub_cancel_right] using
      (F.d.lip l).dist_le_mul x hx y hy
  have hspeed (l : κ) : InSpeedBand H .d (X l) := by
    filter_upwards [F.d.speed l] with t h
    obtain ⟨u,hu,hu'⟩ := h
    exact ⟨u,hu,hu'.sub_const (if l ∈ S then w^5 else 0)⟩
  have order (l k : κ) (h₁ : l ∈ S ∨ τ l ≤ s) (h₂ : k ∈ S ∨ τ k ≤ s)
      (hgap : w-w^5 ≤ X k s-X l s) :
      ∀ t ∈ Icc s H, (X k s-X l s)/2 ≤ X k t-X l t := by
    have h₀ : 2*w^5 < (X k s-X l s)/2 := by linarith only [hw,hgap,hsmall]
    refine edge_threshold_from F.a F.k hg (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1)
      (i := .d) (by intro e; cases e) (by intro e; cases e) hs hv hb.ta hb.tk
      (hlip l) (hlip k) (hspeed l) (by positivity) h₀ ?_
    filter_upwards [hder l h₁,hder k h₂,ae_restrict_mem measurableSet_Icc] with u h₁' h₂' hu
    exact fun h => ⟨_,_,h₁'.1,h₂'.1,h₁'.2,h₂'.2,window_edge_evolution hm ha hb (hsub hu) l k h⟩
  intro t ht
  rcases le_total (launchEdge F S i s) (launchEdge F S j s) with hle|hle
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)] at hd ⊢
    rw [abs_sub_comm (launchEdge F S i t)]
    exact (order i j hi hj hd t ht).trans (le_abs_self _)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hd ⊢
  exact (order j i hj hi hd t ht).trans (le_abs_self _)


theorem window_gaps (hl : LaunchMotion γ F S τ) (hg : 1 < γ)
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (ha : Shapes F.a F.d F.k y φ (meshWidth 0 N))
    (hp : PrincipalMotion γ F S) (hf : ∀ᵐ t ∂dx H, CenterFlow F t)
    (hb : TrialBand.BandBounds F.a F.d F.k V) (hv : V ≤ 1/24) (hs : LaunchStarts F S τ) :
    (∀ t ∈ Icc 0 H, ∀ i ∉ S, 0 < F.d.m i t → ∀ j ∈ S,
      (meshWidth 0 N - (meshWidth 0 N)^5)/2 ≤
        |F.d.X i t - (F.d.X j t - (meshWidth 0 N)^5)|) ∧
    ∀ t ∈ Icc 0 H, ∀ i ∉ S, ∀ j ∉ S, τ i = τ j → 0 < F.d.m i t → 0 < F.d.m j t →
      i ≠ j → meshWidth 0 N / 2 ≤ |F.d.X i t - F.d.X j t| := by
  let w := meshWidth 0 N
  have hw : 0 < w := ha.small.1
  constructor
  · intro t ht i hi hmi j hj
    have ht' : t ∈ Icc (τ i) H := ⟨hl.started hi ht hmi,ht.2⟩
    have h₀ := hs.principal i hi ⟨t,ht',hmi⟩ j hj
    have hgap : w-w^5 ≤ |launchEdge F S i (τ i)-launchEdge F S j (τ i)| := by
      simp only [launchEdge,hi,hj,↓reduceIte,sub_zero]
      have h := abs_add_le (F.d.X i (τ i)-(F.d.X j (τ i)-w^5)) (-(w^5))
      rw [show F.d.X i (τ i)-(F.d.X j (τ i)-w^5)+-(w^5) =
          F.d.X i (τ i) - F.d.X j (τ i) by ring,abs_neg,abs_of_pos (pow_pos hw 5)] at h
      exact sub_le_iff_le_add.mpr (h₀.trans h)
    have h := window_separated hl hg hm ha hp hf hb hv (hl.time i hi) i j
      (Or.inr le_rfl) (Or.inl hj) hgap t ht'
    simpa [launchEdge,hi,hj,w] using
      (div_le_div_of_nonneg_right hgap (by norm_num : (0:ℝ) ≤ 2)).trans h
  intro t ht i hi j hj he hmi hmj hne
  have ht' : t ∈ Icc (τ i) H := ⟨hl.started hi ht hmi,ht.2⟩
  have hgap : w ≤ |launchEdge F S i (τ i)-launchEdge F S j (τ i)| := by
    simpa [launchEdge,hi,hj] using hs.batch i hi j hj he hne ⟨t,ht',hmi⟩ ⟨t,he ▸ ht',hmj⟩
  have h := window_separated hl hg hm ha hp hf hb hv (hl.time i hi) i j
    (Or.inr le_rfl) (Or.inr he.ge) ((sub_le_self w (pow_nonneg hw.le 5)).trans hgap) t ht'
  simpa [launchEdge,hi,hj,w] using
    (div_le_div_of_nonneg_right hgap (by norm_num : (0:ℝ) ≤ 2)).trans h


end Motion

section Entries

variable {Q : JointBook (Fin L) κ ν} {a : Fin L → ℝ} {d : κ → ℝ} {k : ν → ℝ}
    {M : Labels (Fin L) κ ν → GasMatrix} {Tad : Fin L → κ → GasMatrix}
    {Tak : Fin L → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}

theorem pay_in_nonpos (hr : Q.JointRules h B a d k M Tad Tak Tkd)
    (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i) (hk : ∀ r, 0 ≤ k r)
    (i : κ) : Q.input i ≤ 0 := by
  apply add_nonpos
  · refine Finset.sum_nonpos fun l _ => neg_nonpos.mpr (mul_nonneg ?_ ?_)
    · rcases hr.flag l i with hh | hh <;> simp [hh]
    · simpa using (hr.ad l i).signed (Or.inl rfl) (ha l) (hd i)
  · refine Finset.sum_nonpos fun v _ => ?_
    simpa using (hr.kd v i).signed (Or.inr rfl) (hk v) (hd i)

def issued (Q : JointBook (Fin L) κ ν) :=
  (∑ l, ∑ j, (1+Q.D l j) * Q.ad l j) + ∑ l, ∑ v, Q.ak l v

theorem issued_bound (hr : Q.JointRules h B a d k M Tad Tak Tkd)
    (hh : 0 < h) (hB : 0 ≤ B) (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i)
    (hk : ∀ r, 0 ≤ k r) :
    issued Q ≤ 2*(2*B/h) * ((∑ l, a l) * ∑ i, d i) +
      (2*B/h) * ((∑ l, a l) * ∑ r, k r) := by
  apply add_le_add
  · rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_assoc,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have he := ((hr.ad l i).share (Or.inl rfl) (ha l) (hd i) rfl (Or.inl rfl)).bound hh hB (ha l) (hd i)
    have hu := (le_abs_self _).trans he
    rcases hr.flag l i with hD|hD <;> rw [hD] <;> linarith only [hu,abs_nonneg (Q.ad l i),he]
  · rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_assoc,Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => (le_abs_self _).trans
      (((hr.ak l r).share (Or.inl rfl) (ha l) (hk r) rfl (Or.inl rfl)).bound hh hB (ha l) (hk r))


theorem subset_bound (hr : Q.JointRules h B a d k M Tad Tak Tkd)
    (hh : 0 < h) (hB : 0 ≤ B) (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i)
    (hk : ∀ r, 0 ≤ k r) (A : Finset κ) (hA : (∑ i ∈ A, Q.w i) ≤ 4*√w) :
    (∑ i ∈ A, Q.jointRate (ld i)) ≤ 4*√w *
      (2*(2*B/h) * ((∑ l, a l) * ∑ i, d i) + (2*B/h) * ((∑ l, a l) * ∑ r, k r)) := by
  calc
    _ ≤ ∑ i ∈ A, Q.w i * issued Q := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [JointBook.right]
      exact add_le_of_nonpos_left (pay_in_nonpos hr ha hd hk i)
    _ = (∑ i ∈ A, Q.w i) * issued Q := (Finset.sum_mul ..).symm
    _ ≤ _ := by
      have na := Finset.sum_nonneg (s := Finset.univ) (fun i _ => ha i)
      have nd := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hd i)
      have nk := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hk i)
      exact (mul_le_mul_of_nonneg_left (issued_bound hr hh hB ha hd hk)
        (Finset.sum_nonneg (fun i _ => hr.weights.full.2.1 i))).trans
        (mul_le_mul_of_nonneg_right hA (by positivity))

end Entries

/-- At a single point the candidate list is a subset of sites of one
step. The size estimate concerns only candidates inside the two-sided
window, before exclusion by principal d labels. -/
def Candidates (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ) (S : Finset κ)
    (τ : κ → ℝ) (s x : ℝ) (q : κ → ℝ) : Prop :=
  let w := meshWidth 0 N
  ∃ u ∈ Icc 0 H, s ∈ Ico u (u+w) ∧ ∃ m : ℕ, ∃ D : Fin m ↪ κ,
    ∃ e : Fin (Fintype.card S) ≃ S,
      1/(2*√w) ≤ (m:ℝ) ∧
      (∀ i, D i ∉ S ∧ τ (D i) = u ∧ |x - F.d.X (D i) u| ≤ √w) ∧
      q = sendSplit D (launchWeight H₀ w (fun j => F.d.X (D j) u)
        (fun j => F.d.X (e j) u))

def DistinctSites (F : MeshRun (Fin L) κ ν N n H) (S : Finset κ) (τ : κ → ℝ) : Prop :=
  ∀ i ∉ S, ∀ j ∉ S, τ i = τ j → i ≠ j →
    meshWidth 0 N ≤ |F.d.X i (τ i) - F.d.X j (τ i)|

omit [Fintype κ] [Fintype ν] in
theorem Candidates.cap {q : κ → ℝ} (hq : Candidates F H₀ S τ s x q)
    (hc : IsCutProfile H₀) (hw : 0 < meshWidth 0 N)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S)) (hd : DistinctSites F S τ) :
    ∃ u ≤ s, ∀ i, q i ≠ 0 → τ i = u ∧ q i ≤ 4*√(meshWidth 0 N) ∧
      ∀ j ∈ S, meshWidth 0 N ≤ |F.d.X i (τ i) - F.d.X j (τ i)| := by
  obtain ⟨u,_,hs,m,D,e,hsize,hsite,rfl⟩ := hq
  let w := meshWidth 0 N
  let X := fun j => F.d.X (D j) u
  let Y := fun j => F.d.X (e j) u
  have hn : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hsize
  have hp : 10 * Fintype.card S ≤ m := by
    have h := sqrt_le_iff.mpr ⟨by positivity,hf⟩
    have hh := (le_div_iff₀ (by positivity)).mp h
    have hp' : 10 * (Fintype.card S : ℝ) ≤ 1 / (2*√(meshWidth 0 N)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [sqrt_nonneg (meshWidth 0 N)])
    exact_mod_cast hp'.trans hsize
  have hdist (i j : Fin m) (hne : i ≠ j) : w ≤ |X i-X j| := by
    have hz := hd _ (hsite i).1 _ (hsite j).1
      ((hsite i).2.1.trans (hsite j).2.1.symm) (D.injective.ne hne)
    rw [(hsite i).2.1] at hz
    exact hz
  obtain ⟨_,hb,hfar⟩ := launchWeight_bounds hc hw hdist (by exact_mod_cast hn) hp Y
  have hcap : 2/(m:ℝ) ≤ 4*√(meshWidth 0 N) := (div_le_iff₀ hn).mpr
    (by linarith [(div_le_iff₀ (by positivity : 0 < 2*√(meshWidth 0 N))).mp hsize])
  refine ⟨u,hs.1,?_⟩
  intro i hi
  have hi' : i ∈ Set.range D := by
    by_contra hh
    apply hi
    apply Finset.sum_eq_zero
    intro j _
    have hne : D j ≠ i := fun h => hh ⟨j,h⟩
    simp [atomSplit,hne]
  obtain ⟨j,rfl⟩ := hi'
  have he : sendSplit D (launchWeight H₀ w X Y) (D j) = launchWeight H₀ w X Y j := by
    rw [sendSplit,Finset.sum_eq_single j]
    · simp [atomSplit]
    · intro a _ ha
      simp [atomSplit,D.injective.ne ha]
    · simp
  refine ⟨(hsite j).2.1,he.le.trans ((hb j).2.trans hcap),?_⟩
  intro l hl
  have hpos := lt_of_le_of_ne (hb j).1 (fun h => hi (he.trans h.symm))
  have h := hfar j hpos (e.symm ⟨l,hl⟩)
  simpa [X,Y,(hsite j).2.1,w] using h.le

/-- This local specification contains no estimate for a final mass,
overlap integral, principal clearance, pre-launch mass or rate sum. -/
structure LaunchRows (γ T : ℝ) (F : MeshRun (Fin L) κ ν N n H)
    (H₀ : ℝ → ℝ) (S : Finset κ) (τ : κ → ℝ) : Prop where
  fine : meshWidth 0 N ≤ launchResolution (Fintype.card S)
  time : ∀ i ∉ S, τ i ∈ Icc 0 H
  sites : DistinctSites F S τ
  zero : ∀ i ∉ S, F.d.m i 0 = 0
  velocity : ∀ i ∉ S, ∀ᵐ t ∂volume.restrict (Icc (τ i) H),
    F.v t (ld i) = -acousticC γ (log (pressure γ (F.U t (F.d.X i t))))
      (entropy γ (F.U t (F.d.X i t)))
  weights : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x,
    ∃ Q : JointBook (Fin L) κ ν, ∃ Tad Tak Tkd,
      (F.P s x).rate = Q.jointRate ∧
      Q.JointRules (stateMatrix γ (reference γ) 0 0) T
        (F.a.labelDensity s x) (F.d.labelDensity s x) (F.k.labelDensity s x)
        (meshColumns γ F H₀ S s) Tad Tak Tkd ∧
      (issued Q ≠ 0 → Candidates F H₀ S τ s x Q.w) ∧
      ∀ l i, Tad l i = 0 ∨ Tad l i = runMixB γ F s x (la l) (ld i)

variable (f : FiniteRun γ V T F H₀ φ r S y) (b : LaunchRows γ T F H₀ S τ)

include b in
theorem active_launch (hw : 0 < meshWidth 0 N) (bd : F.d.Balances (spaceRate F.P ∘ ld))
    (hc : IsCutProfile H₀) (i : κ) (hi : i ∉ S)
    (ht : t ∈ Icc 0 H) (hm : 0 < F.d.m i t) :
    τ i ≤ t ∧ ∀ j ∈ S, meshWidth 0 N ≤ |F.d.X i (τ i) - F.d.X j (τ i)| := by
  by_contra h
  have hrate : ∀ᵐ s ∂volume.restrict (Icc 0 t), spaceRate F.P (ld i) s ≤ 0 := by
    have hsub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub b.weights,
      ae_restrict_mem measurableSet_Icc] with s hs hs'
    apply integral_nonpos_of_ae
    filter_upwards [hs] with x hx
    obtain ⟨Q,_,_,_,he,hj,hcnd,_⟩ := hx
    have hbirth : Q.birth i = 0 := by
      change Q.w i * issued Q = 0
      by_contra hpos
      obtain ⟨u,hu,hsite⟩ := (hcnd (right_ne_zero_of_mul hpos)).cap hc hw b.fine b.sites
      obtain ⟨heq,_,hfar⟩ := hsite i (left_ne_zero_of_mul hpos)
      exact h ⟨heq.le.trans (hu.trans hs'.2),hfar⟩
    rw [he,JointBook.right,hbirth,add_zero]
    exact pay_in_nonpos hj (F.a.density_pos (hsub hs') x) (F.d.density_pos (hsub hs') x)
      (F.k.density_pos (hsub hs') x) i
  rw [bd.2 i t ht,b.zero i hi,zero_add,Function.comp_apply,max_eq_right (integral_nonpos_of_ae hrate)] at hm
  exact lt_irrefl _ hm

include b in
theorem motion_and_starts (hw : 0 < meshWidth 0 N) (bd : F.d.Balances (spaceRate F.P ∘ ld))
    (hc : IsCutProfile H₀) :
    LaunchMotion γ F S τ ∧ LaunchStarts F S τ := by
  refine ⟨⟨b.time,?_,b.velocity⟩,?_,?_⟩
  · intro i hi t ht h
    exact le_antisymm (le_of_not_gt fun hp => h.not_ge (active_launch b hw bd hc i hi ht hp).1)
      (F.d.pos i t ht)
  · rintro i hi ⟨t,ht,hp⟩
    exact (active_launch b hw bd hc i hi ⟨(b.time i hi).1.trans ht.1,ht.2⟩ hp).2
  · exact fun i hi j hj he hn _ _ => b.sites i hi j hj he hn

def windowCoeff (γ T : ℝ) : ℝ := 4*24*(2*T/(stateMatrix γ (reference γ) 0 0))

theorem windowCoeff_pos (γ : ℝ) (hT : 0 < T) : 0 < windowCoeff γ T := by
  have h₀ : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  unfold windowCoeff
  positivity

/- A set of ordinary labels with at most one member per step has
a common fraction bound on the incoming mass at every interaction.
The set may be chosen after the observation time is known. -/
include f b in
theorem group_bound (hc : IsCutProfile H₀) (hT : 0 < T)
    (A : Finset κ) (hinj : Set.InjOn τ A) :
    let h := stateMatrix γ (reference γ) 0 0
    ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x,
      (∑ i ∈ A, (F.P s x).rate (ld i)) ≤ 4*√(meshWidth 0 N) *
        (2*(2*T/h)*(bandDensity F.a.X F.a.m F.a.φ s x * bandDensity F.d.X F.d.m F.d.φ s x) +
           2*T/h*(bandDensity F.a.X F.a.m F.a.φ s x * bandDensity F.k.X F.k.m F.k.φ s x)) := by
  intro h
  have hh : 0 < h := exp_pos _
  filter_upwards [b.weights,ae_restrict_mem measurableSet_Icc] with s hr hs
  filter_upwards [hr] with x hx
  obtain ⟨Q,_,_,_,he,hj,hcnd,_⟩ := hx
  have ha := F.a.density_pos hs x
  have hd := F.d.density_pos hs x
  have hk := F.k.density_pos hs x
  rw [he]
  by_cases hz : issued Q = 0
  · have h₁ := F.a.density_nonneg s hs x
    have h₂ := F.d.density_nonneg s hs x
    have h₃ := F.k.density_nonneg s hs x
    refine le_trans (b := (0:ℝ)) (Finset.sum_nonpos fun i _ => ?_) (by positivity)
    rw [JointBook.right,show Q.birth i = Q.w i * issued Q by rfl,hz,mul_zero,add_zero]
    exact pay_in_nonpos hj ha hd hk i
  obtain ⟨u,_,hsite⟩ := (hcnd hz).cap hc f.plan.small.1 b.fine b.sites
  apply subset_bound hj hh hT.le ha hd hk A
  by_cases hp : ∃ i ∈ A, Q.w i ≠ 0
  · obtain ⟨i,hi,hp⟩ := hp
    rw [Finset.sum_eq_single_of_mem i hi]
    · exact (hsite i hp).2.1
    intro j hj hne
    by_contra h
    exact hne (hinj hj hi ((hsite j h).1.trans (hsite i hp).1.symm))
  · push Not at hp
    rw [Finset.sum_eq_zero hp]
    positivity

include f b in
theorem group_mass (hc : IsCutProfile H₀) (hT : 0 < T)
    (ht : t ∈ Icc 0 H) (A : Finset κ) (hO : ∀ i ∈ A, i ∉ S) (hinj : Set.InjOn τ A)
    (hu : Spend F.a F.d F.k F.P (stateMatrix γ (reference γ) 0 0) T)
    (hb : TrialBand.BandBounds F.a F.d F.k V) :
    (∑ i ∈ A, F.d.m i t) ≤ windowCoeff γ T * √(meshWidth 0 N) * V^2 := by
  let h := stateMatrix γ (reference γ) 0 0
  let w := meshWidth 0 N
  have hh : 0 < h := exp_pos _
  have hH := ht.1.trans ht.2
  have hsub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
  have hi (i : κ) : IntegrableOn (spaceRate F.P (ld i)) (Icc 0 t) :=
    (f.rate_int hT _).mono_set hsub
  have eq (i : κ) (hi : i ∈ A) :
      F.d.m i t = ∫ s in Icc 0 t, spaceRate F.P (ld i) s := by
    rw [(f.balances hH hT t ht).2.1 i,TrialBand.signedMass,b.zero _ (hO _ hi),
      zero_add,intervalIntegral.integral_of_le ht.1,integral_Icc_eq_integral_Ioc]
    rfl
  rw [Finset.sum_congr rfl eq,← integral_finsetSum _ (fun i _ => hi i)]
  have had := (F.a.overlap_integrable F.d).const_mul (2*(2*T/h))
  have hak := (F.a.overlap_integrable F.k).const_mul (2*T/h)
  let R := fun s => 4*√w * (2*(2*T/h)*F.a.overlap F.d s + (2*T/h)*F.a.overlap F.k s)
  have hr : IntegrableOn R (Icc 0 H) := (had.add hak).const_mul _
  have hineq : ∀ᵐ s ∂volume.restrict (Icc 0 t), (∑ i ∈ A, spaceRate F.P (ld i) s) ≤ R s := by
    apply ae_restrict_of_ae_restrict_of_subset hsub
    filter_upwards [group_bound f b hc hT A hinj,hu.rate_slices,
      (F.a.band_product_integrable F.d).prod_right_ae,
      (F.a.band_product_integrable F.k).prod_right_ae] with s hs hj hd hk
    have hm := integral_mono_ae
      (integrable_finsetSum A (fun i _ => hj (ld i)))
      (((hd.const_mul (2*(2*T/h))).add (hk.const_mul (2*T/h))).const_mul (4*√w)) hs
    rw [integral_finsetSum _ (fun i _ => hj (ld i)),integral_const_mul,
      integral_add' (hd.const_mul _) (hk.const_mul _),integral_const_mul,integral_const_mul] at hm
    exact hm
  have hnn : 0 ≤ᵐ[volume.restrict (Icc 0 H)] R := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hn (D : TrialBand κ .d H) : 0 ≤ F.a.overlap D s :=
      integral_nonneg fun x => mul_nonneg (F.a.density_nonneg _ hs x) (D.density_nonneg _ hs x)
    have hn' : 0 ≤ F.a.overlap F.k s := integral_nonneg fun x =>
      mul_nonneg (F.a.density_nonneg _ hs x) (F.k.density_nonneg _ hs x)
    have hd := hn F.d
    change 0 ≤ R s
    unfold R
    positivity
  refine (integral_mono_ae (integrable_finsetSum A fun i _ => hi i)
    (hr.mono_set hsub) hineq).trans ((setIntegral_mono_set hr hnn hsub.eventuallyLE).trans ?_)
  unfold R
  rw [integral_const_mul,integral_add had hak,integral_const_mul,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hb.ad (by positivity : 0 ≤ 2*(2*T/h)))
    (mul_le_mul_of_nonneg_left hb.ak (by positivity : 0 ≤ 2*T/h)))
    (by positivity : 0 ≤ 4*√w)).trans_eq (by unfold windowCoeff h w; ring)

include f b in
theorem ordinary_window (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hH : 0 ≤ H) (hT : 0 < T) (hp : PrincipalMotion γ F S)
    (hv : V ∈ Ioc (0:ℝ) (1/24))
    (hsmall : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1) :
    OrdinaryWindow F S (windowCoeff γ T) V ∧ OrdinarySpeed γ F S ∧
    ∀ t ∈ Icc 0 H, ∀ i ∉ S, 0 < F.d.m i t → ∀ j ∈ S,
      (meshWidth 0 N - (meshWidth 0 N)^5)/2 ≤
      |F.d.X i t - (F.d.X j t - (meshWidth 0 N)^5)| := by
  obtain ⟨hu,hbands,_⟩ := f.bounds hH hv.1 hT hsmall
  obtain ⟨hl,hs⟩ := motion_and_starts b f.plan.small.1 f.bd hc
  obtain ⟨he,hsep⟩ := window_gaps hl hg f.motion f.plan hp f.centers hbands hv.2 hs
  refine ⟨?_,hl.ordinarySpeed,he⟩
  intro t ht z
  let w := meshWidth 0 N
  let I := Icc z (z+4*w^5)
  let A := (Sᶜ).filter (fun i => 0 < F.d.m i t ∧ F.d.X i t ∈ Icc (z-w^5) (z+5*w^5))
  have hw : 0 < w := f.plan.small.1
  have hw' : w^5 ≤ w*(1/16)^4 := by
    rw [show w^5 = w*w^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le f.plan.small.2 4) hw.le
  have hO (i : κ) (hi : i ∈ A) : i ∉ S := Finset.mem_compl.mp (Finset.mem_filter.mp hi).1
  have hinj : Set.InjOn τ A := by
    intro i hi j hj hij
    obtain ⟨hmi,hxi₁,hxi₂⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hmj,hxj₁,hxj₂⟩ := (Finset.mem_filter.mp hj).2
    by_contra hne
    have hh : w/2 ≤ |F.d.X i t - F.d.X j t| :=
      hsep t ht i (hO _ hi) j (hO _ hj) hij hmi hmj hne
    exact hh.not_gt (abs_lt.mpr ⟨by linarith only [hw,hw',hxi₁,hxj₂],
      by linarith only [hw,hw',hxi₂,hxj₁]⟩)
  have hbound := group_mass f b hc hT ht A hO hinj hu hbands
  have hslice (x) (hx : x ∈ I) :
      (∑ i ∈ Sᶜ, F.d.labelDensity t x i) = ∑ i ∈ A, F.d.labelDensity t x i := by
    symm
    apply Finset.sum_filter_of_ne
    intro i _ hi
    have hp : 0 < F.d.m i t :=
      lt_of_le_of_ne (F.d.pos i _ ht) (Ne.symm (left_ne_zero_of_mul hi))
    refine ⟨hp,?_⟩
    have hdis : |x-F.d.X i t| < w^5 := by
      by_contra! h
      apply hi
      rw [TrialBand.labelDensity,(f.plan.right i).2,leafShape_zero f.plan.kernel
        (pow_pos hw 5) h,mul_zero]
    obtain ⟨hl,hu⟩ := abs_lt.mp hdis
    constructor <;> linarith only [hl,hu,hx.1,hx.2]
  change (∫ x in I, ∑ i ∈ Sᶜ, F.d.labelDensity t x i) ≤ _
  rw [setIntegral_congr_fun measurableSet_Icc hslice,
    integral_finsetSum _ (fun i _ => (F.d.label_spec ht i).2.2.integrableOn)]
  refine (Finset.sum_le_sum fun i _ => ?_).trans hbound
  exact (setIntegral_le_integral (F.d.label_spec ht i).2.2
    (ae_of_all _ (F.d.label_spec ht i).2.1)).trans_eq (F.d.label_mass i)

section Stationary

variable {Q : JointBook (Fin L) κ ν} {a : Fin L → ℝ} {d : κ → ℝ} {k : ν → ℝ}
    {M : Labels (Fin L) κ ν → GasMatrix} {Tad : Fin L → κ → GasMatrix}
    {Tak : Fin L → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}

theorem one_ad_le (hr : Q.JointRules h B a d k M Tad Tak Tkd)
    (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i) (hk : ∀ r, 0 ≤ k r) (l i) :
    Q.ad l i ≤ issued Q := by
  have hn (l i) : 0 ≤ Q.ad l i := by
    simpa using (hr.ad l i).signed (Or.inl rfl) (ha l) (hd i)
  have hp (l i) : Q.ad l i ≤ (1+Q.D l i)*Q.ad l i := by
    rcases hr.flag l i with h|h <;> rw [h] <;> linarith only [hn l i]
  refine (hp l i).trans (le_add_of_le_of_nonneg ?_ ?_)
  · exact (Finset.single_le_sum (f := fun i => (1+Q.D l i)*Q.ad l i)
      (fun i _ => (hn l i).trans (hp l i)) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun l => ∑ i, (1+Q.D l i)*Q.ad l i)
        (fun l _ => Finset.sum_nonneg fun i _ => (hn l i).trans (hp l i)) (Finset.mem_univ l))
  · refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun v _ => ?_
    simpa using (hr.ak j v).signed (Or.inl rfl) (ha j) (hk v)

omit [Fintype κ] [Fintype ν] in
theorem Candidates.no_principal {q : κ → ℝ} (hq : Candidates F H₀ S τ s x q)
    (i : κ) (hi : i ∈ S) : q i = 0 := by
  obtain ⟨u,_,_,m,D,e,_,hsite,rfl⟩ := hq
  apply Finset.sum_eq_zero
  intro j _
  have hne : D j ≠ i := fun h => (hsite j).1 (h.symm ▸ hi)
  simp [atomSplit,hne]

def contactCoeff (γ T : ℝ) := 32*shockCoeff γ*(2*T/(stateMatrix γ (reference γ) 0 0))

theorem contactCoeff_pos (hg : 1 < γ) (hT : 0 < T) : 0 < contactCoeff γ T := by
  have h₀ : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  have hs := shockCoeff_pos hg
  unfold contactCoeff
  positivity

/-- The averaged outgoing ordinary column has zero entropy entry.
The ad target vanishes off the gate and is a bracket elsewhere.
Together these facts give (7.13) at any active point. -/
theorem ad_contact (hg : 1 < γ) (hc : IsCutProfile H₀) (hT : 0 < T)
    (ht : t ∈ Icc 0 H) (hv : V ∈ Icc (0:ℝ) (1/4))
    (hmt : bandsMass F.a F.d F.k t ≤ 2*V)
    (hm : BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R)
    (hcontrol : ColumnControl γ V (stateMatrix γ (reference γ) 0 0)
      (fun x => stateMatrix γ (F.U t x)))
    (hr : Q.JointRules (stateMatrix γ (reference γ) 0 0) T (F.a.labelDensity t x)
      (F.d.labelDensity t x) (F.k.labelDensity t x) (meshColumns γ F H₀ S t) Tad Tak Tkd)
    (hn : issued Q ≠ 0 → ∀ i ∈ S, Q.w i = 0)
    (hbr : ∀ l i, Tad l i = 0 ∨ Tad l i = runMixB γ F t x (la l) (ld i))
    (l i) : 0 ≤ Q.yad l i ∧ |Q.yad l i| ≤ contactCoeff γ T * V^2 *
        (F.a.labelDensity t x l * F.d.labelDensity t x i) := by
  let h := stateMatrix γ (reference γ) 0 0
  let Z := fun x => stateMatrix γ (F.U t x)
  let M := meshColumns γ F H₀ S t
  have hh : 0 < h := exp_pos _
  have ha := F.a.density_pos ht x
  have hd := F.d.density_pos ht x
  have hk := F.k.density_pos ht x
  have had : 0 ≤ Q.ad l i := by
    simpa using (hr.ad l i).signed (Or.inl rfl) (ha l) (hd i)
  have hb := ((hr.ad l i).share (Or.inl rfl) (ha l) (hd i) rfl (Or.inl rfl)).bound
    hh hT.le (ha l) (hd i)
  have hpos := contactCoeff_pos hg hT
  by_cases hz : Q.ad l i = 0
  · have hzero : Q.yad l i = 0 := by
      rcases hr.ad l i with ⟨_,hy,_⟩ | ⟨_,hA,hs,he⟩
      · exact hy
      have hy := (hs.coefficients he hh hA (ha l) (hd i) (Or.inl rfl)).2.2
      rw [hz,abs_zero,mul_zero] at hy
      exact abs_nonpos_iff.mp hy
    rw [hzero,abs_zero]
    exact ⟨le_rfl,mul_nonneg (mul_nonneg hpos.le (sq_nonneg V)) (mul_nonneg (ha l) (hd i))⟩
  have hp := hn ((lt_of_lt_of_le (lt_of_le_of_ne had (Ne.symm hz))
    (one_ad_le hr ha hd hk l i)).ne')
  have hs : SliceColumns F.a F.d F.k (Q.register l) γ t Z M := by
    refine ⟨hr.weights.full.2,hr.flag,groupWeight H₀ (meshWidth 0 N)
      (fun i => F.a.X i 0) t,?_,?_,?_,fun _ => rfl⟩
    · intro l m
      unfold groupWeight cutArray
      split
      · exact right_mem_Icc.mpr zero_le_one
      · exact cutWeight_range hc _ _ _
    · intro l
      simp only [M,meshColumns,la,Sum.elim_inl,Z]
      congr 1
    · intro j
      by_cases hj : j ∈ S
      · right
        exact ⟨hp j hj,by simp [M,Z,meshColumns,ld,hj]⟩
      · left
        simp [M,Z,meshColumns,ld,hj]
  have hcol := hs.columns hg ht hmt
  obtain ⟨a,hl⟩ := hcol.left l
  obtain ⟨n,hi⟩ := hcol.input hg i
  have hstat : MassColumn γ V Z 0 (-1) 0 (-1) (-1) (M (lk Q.dest)) := hcol.stationary _
  have hout : MassColumn γ V Z (-1) 0 (-1) 0 0 (sumColumn M Q.send) := hcol.out
  have hadcol : AdColumns h (M (la l)) (sumColumn M Q.send) (M (ld i)) (M (lk Q.dest)) (Tad l i) := by
    rcases hbr l i with he|he
    · rw [he]
      exact ⟨rfl,γ,V,a,n,Z,hg,hcontrol,hl,hout,hi,hstat⟩
    · rw [he]
      exact AdColumns.of_fields hg hcontrol hl hout hi hstat _ _ _
        (hm.left t ht l).2 (hm.right t ht i).2
  have he : Q.ad l i • rowColumn (Q.D l i) (M (la l)) (sumColumn M Q.send) (M (ld i)) +
      Q.yad l i • M (lk Q.dest) = Tad l i := (hr.ad l i).row_eq
  have hy := hadcol.gain he (hr.flag l i) had
  have hid : Q.yad l i = (M (la l) 2 2 - Q.D l i * M (ld i) 2 2) * Q.ad l i := by
    have h₁ := (congrArg (fun N : GasMatrix => N 2 2) he).trans hadcol.1
    have hk : M (lk Q.dest) 2 2 = -1 := le_antisymm
      (hcontrol hstat).2.2.1.2 (hcontrol hstat).2.2.1.1
    have ho : sumColumn M Q.send 2 2 = 0 := hcol.out_entropy hcontrol
    simp only [rowColumn,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,hk,ho,mul_zero,add_zero] at h₁
    linarith only [h₁]
  have hsmall : 2*V ≤ 1/2 := by linarith [hv.2]
  have hleft := (hcontrol hl).2.2.1.2.trans (hl.quadratic hg hv.1 hsmall rfl).2
  have hin := (hi.quadratic hg hv.1 hsmall rfl).1.trans (hcontrol hi).2.2.1.1
  have hcoeff : M (la l) 2 2 - Q.D l i * M (ld i) 2 2 ≤ 32*shockCoeff γ*V^2 := by
    have hp := mul_nonneg (shockCoeff_pos hg).le (sq_nonneg V)
    rcases hr.flag l i with e|e <;> rw [e] <;> linarith only [hp,hleft,hin]
  refine ⟨hy,?_⟩
  rw [abs_of_nonneg hy,hid]
  have hpos := shockCoeff_pos hg
  exact ((mul_le_mul_of_nonneg_right hcoeff had).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb)
      (by positivity : 0 ≤ 32*shockCoeff γ*V^2))).trans_eq (by unfold contactCoeff; ring)

private theorem row_sum_bound {ι : Type} [Fintype ι] {u : ι → ℝ} {v : κ → ℝ} {C : ℝ} {f : ι → κ → ℝ}
    (h : ∀ i j, |f i j| ≤ C * (u i * v j)) :
    ∑ i, |∑ j, f i j| ≤ C * ((∑ i, u i) * (∑ j, v j)) := by
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j)

theorem stationary_bound (hr : Q.JointRules h B a d k M Tad Tak Tkd)
    (hh : 0 < h) (hB : 0 ≤ B) (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i)
    (hk : ∀ r, 0 ≤ k r) {C : ℝ} (hc : ∀ l i, |Q.yad l i| ≤ C * (a l * d i)) :
    (∑ r, |Q.jointRate (lk r)|) ≤ C*((∑ l, a l)*(∑ i, d i)) +
      36*B*((∑ r, k r)*(∑ l, a l)) + 36*B*((∑ r, k r)*(∑ i, d i)) := by
  have hak (r : ν) (l : Fin L) : |Q.yak l r| ≤ 36*B*(k r*a l) := by
    rw [mul_comm (k r)]
    exact (hr.ak l r).stationary_bound hh hB (Or.inl rfl) (ha l) (hk r)
  have hkd (r : ν) (i : κ) : |Q.ykd r i| ≤ 36*B*(k r*d i) :=
    (hr.kd r i).stationary_bound hh hB (Or.inr rfl) (hk r) (hd i)
  calc
    _ ≤ ∑ r, (|(if Q.dest = r then ∑ l, ∑ i, Q.yad l i else 0)| +
          |∑ l, Q.yak l r| + |∑ i, Q.ykd r i|) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Q.stationary]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
      refine add_le_add (add_le_add ?_ (row_sum_bound (f := fun r l => Q.yak l r) hak))
        (row_sum_bound hkd)
      simp only [apply_ite abs,abs_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (row_sum_bound hc)



end Stationary

include f b in
theorem stationary_quartic (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hH : 0 ≤ H) (hT : 0 < T) (hv : V ∈ Ioc (0:ℝ) (1/4))
    (hsmall : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1)
    (habs : 288*T*V ≤ 1/2) (hcontrol : UniformColumns γ H V (reference γ)) :
    F.k.total H ≤ 16*contactCoeff γ T*V^4 := by
  obtain ⟨hu,hb,htot⟩ := f.bounds hH hv.1 hT hsmall
  let C := contactCoeff γ T
  have hC : 0 < C := contactCoeff_pos hg hT
  have hh : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  have hsys := f.motion.preliminary (right_mem_Icc.mpr hH) hv.1 htot
  have h₁ := (F.a.overlap_integrable F.d).const_mul (C*V^2)
  have h₂ := (F.k.overlap_integrable F.a).const_mul (36*T)
  have h₃ := (F.k.overlap_integrable F.d).const_mul (36*T)
  have hi : ∀ᵐ t ∂volume.restrict (Icc 0 H), (∑ v, |spaceRate F.P (lk v) t|) ≤
      C*V^2 * F.a.overlap F.d t + 36*T * F.k.overlap F.a t + 36*T * F.k.overlap F.d t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,b.weights,hu.rate_slices,
      (F.a.band_product_integrable F.d).prod_right_ae,
      (F.k.band_product_integrable F.a).prod_right_ae,
      (F.k.band_product_integrable F.d).prod_right_ae] with t ht hr hir iad ika ikd
    have hmt := (bandsMass_mono F.a F.d F.k ht (right_mem_Icc.mpr hH) ht.2).trans htot
    obtain ⟨hcol,_⟩ := hcontrol (right_mem_Icc.mpr hH) hsys t ht
    have ha := iad.const_mul (C*V^2)
    have hd := ika.const_mul (36*T)
    have hk := ikd.const_mul (36*T)
    refine (TrialBand.space_abs_sum (f := fun v x => (F.P t x).rate (lk v))
      (fun v => hir (lk v))).trans ?_
    have h := integral_mono_ae
      (integrable_finsetSum Finset.univ (fun v _ => (hir (lk v)).abs))
      ((ha.add hd).add hk) (by
        filter_upwards [hr] with x hx
        obtain ⟨Q,_,_,_,he,hj,hcnd,hbr⟩ := hx
        simp only [he]
        exact stationary_bound hj hh hT.le (F.a.density_pos ht x) (F.d.density_pos ht x)
          (F.k.density_pos ht x) (C := C*V^2) (fun l i =>
            (ad_contact hg hc hT ht ⟨hv.1.le,hv.2⟩ hmt f.motion hcol hj
              (fun h => (hcnd h).no_principal) hbr l i).2))
    rw [integral_add' (ha.add hd) hk,integral_add' ha hd,integral_const_mul,
      integral_const_mul,integral_const_mul] at h
    exact h
  have h := integral_mono_ae
    (integrable_finsetSum Finset.univ (fun v _ => (f.bk.1 v).abs)) ((h₁.add h₂).add h₃) hi
  rw [integral_finsetSum _ (fun v _ => (f.bk.1 v).abs),
    integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂,integral_const_mul,
    integral_const_mul,integral_const_mul] at h
  have h0 : F.k.total 0 = 0 := by
    simp [TrialBand.total,runningMass,fun v => (f.plan.stationary v).1]
  have hk := F.k.balance_total f.bk (right_mem_Icc.mpr hH)
  rw [h0,zero_add] at hk
  have hu' := ((hk.trans h).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb.ad (by positivity : 0 ≤ C*V^2))
      (mul_le_mul_of_nonneg_left (F.k.cross_linear F.a (fun h => by cases h) hH hb.ta)
        (by positivity : 0 ≤ 36*T))) (mul_le_mul_of_nonneg_left
        (F.k.cross_linear F.d (fun h => by cases h) hH hb.td) (by positivity : 0 ≤ 36*T))))
  have hrem := mul_le_mul_of_nonneg_right habs (F.k.nonneg_total (right_mem_Icc.mpr hH))
  change F.k.total H ≤ 16*C*V^4
  linarith only [hu',hrem]

section Split
variable {i j : Fin L}

theorem paired_velocity_gap (hg : 1 < γ) (hv : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R) (ht : t ∈ Icc 0 H)
    (hb : bandsMass F.a F.d F.k t ≤ 2*V) (hV : 2*V ≤ 1/2) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hs : SharedSpeed F.a H₀ (meshWidth 0 N))
    (hφ : IsLeafKernel φ) (hf : ∀ i, F.a.φ i = leafShape φ ((meshWidth 0 N)^5))
    (hd : AdjacentGaps F.a H₀ (meshWidth 0 N) t) (hij : j.val = i.val + 1)
    (hz : groupWeight H₀ (meshWidth 0 N) (fun k => F.a.X k 0) t i j = 0)
    (hvel : ∀ l, F.v t (la l) = waveReference γ F H₀ t l *
      exp (-speedCorrection γ (bandsQ F.a F.d F.k t) (F.R t)
        (precedingWaves F.a H₀ (meshWidth 0 N) t l)))
    (hv' : ∀ l, F.v t (la l) ≤ 3/2) :
    -(3/2)*(∫ x in F.a.X i t + (meshWidth 0 N)^5..F.a.X j t - (meshWidth 0 N)^5,
      bandDensity F.d.X F.d.m F.d.φ t x + bandDensity F.k.X F.k.m F.k.φ t x) ≤
      F.v t (la j) - F.v t (la i) := by
  let w := meshWidth 0 N
  let z : κ ⊕ ν → Labels (Fin L) κ ν := Sum.elim ld lk
  let Q := bandsQ F.a F.d F.k t
  let A := waveLeft F.a H₀ w t
  let B := waveRight F.a H₀ w t
  let M := waveMass F.a H₀ w t
  let E := fun l => speedCorrection γ Q (F.R t) (precedingWaves F.a H₀ w t l)
  let q := fun l x => F.a.labelDensity t x l
  let m := fun l => F.m t (la l)
  let W := fun u => Q (z u)
  let R := fun u => F.R t (z u)
  have hab : A i ≤ B i := sub_nonneg.mp (wave_width hc hw ht hs i).1
  have hbd : B i ≤ A j := hd.edge_order hc hw.1 hs ht (by omega) (not_lt.mpr hz.le)
  obtain ⟨hm,hm'⟩ := hv.fields ht hb
  have hr (u : κ ⊕ ν) : SpeedLabel γ V (R u) := by
    rcases u with l|r
    · refine Or.inr ⟨-1,Or.inr rfl,_,hm' l,?_⟩
      rw [neg_neg]
      exact (hv.right t ht l).2
    exact Or.inl (hv.fixed t ht r).1
  have hspec (u) := bandsQ_spec F.a F.d F.k ht (z u)
  have hsp (x) : HasDerivAt (fun y => stateMatrix γ (F.U t y))
      (stateMatrix γ (F.U t x) * speedMix γ 1 q m W R x) x := by
    have h := hv.spatial t ht x
    have he : mixR (fun e => Q e x) (F.R t) = speedMix γ 1 q m W R x := by
      unfold speedMix mixR
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,add_assoc]
      change (∑ l, q l x • F.R t (la l)) + _ = _
      simp only [fun l => (hv.left t ht l).2]
      rfl
    rw [← he]
    exact h
  have he (l) : F.v t (la l) = waveModulus γ 1 (F.U t (A l)) (M l) (E l) := by
    rw [hvel,waveModulus,one_mul]
    rfl
  have hs' (l) := (he l).symm.trans_le (hv' l)
  have hcut : E j - E i = ∫ x in A i..B i, labelRateSum γ W R x :=
    hd.correction_dk hc hw.1 hs ht hij hz hg hv
  have hu := velocity_gap (U := F.U t) (q := q) (m := m) (w := W) (R := R)
    hg (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1) hab hbd hV hm hr
    (fun l => (F.a.label_spec ht l).1) (fun u => (hspec u).1)
    (fun l => (F.a.label_spec ht l).2.2) (fun l => (F.a.label_spec ht l).2.1)
    (fun u => (hspec u).2.1) hsp (wave_mass_le ht F.a H₀ w i).1
    (wave_mass_le ht F.a H₀ w j).1 (wave_mass_interval hc hw ht hs hφ hf i hbd)
    hcut (hs' i) (hs' j)
  have hw' (x : ℝ) : (∑ u, W u x) =
      bandDensity F.d.X F.d.m F.d.φ t x + bandDensity F.k.X F.k.m F.k.φ t x := by
    rw [Fintype.sum_sum_type]
    rfl
  obtain ⟨hi,hj⟩ := hd.edges hc hw.1 hs ht hij hz
  rw [← hi,← hj,he j,he i]
  simpa only [one_mul,hw'] using hu


theorem paired_split_differential (hg : 1 < γ) (hv : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hb : bandsMass F.a F.d F.k H ≤ 2*V) (hV : 2*V ≤ 1/2) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hφ : IsLeafKernel φ) (hf : ∀ i, F.a.φ i = leafShape φ ((meshWidth 0 N)^5))
    (hs : SharedSpeed F.a H₀ (meshWidth 0 N)) (hm : WaveMotion γ F H₀)
    (hvelA : ∀ i, AcousticBand H (-1) (F.a.X i))
    (hflow : ∀ᵐ t ∂dx H, CenterFlow F t) :
    SplitDifferential F.a F.d F.k H₀ (meshWidth 0 N) (3/2) := by
  let w := meshWidth 0 N
  have hall : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ l, ∃ v : ℝ,
      |v + (-1)| < 1/2 ∧ HasDerivAt (F.a.X l) v t := ae_all_iff.mpr hvelA
  unfold dx at hflow
  rw [restrict_Ioo_eq_restrict_Icc] at hflow
  filter_upwards [hflow,hm,hall,ae_restrict_mem measurableSet_Icc] with t ht hm' ha ht'
  intro hd i j hij hz
  have hv' (l) : F.v t (la l) ≤ 3/2 := by
    obtain ⟨u,hu,he⟩ := ha l
    rw [(ht.1 l).unique he]
    linarith only [(abs_lt.mp hu).2]
  have hvel (l) := hm' l ⟨l,(group_equivalence hc hw.1 _ t).refl _⟩
  have hd' : AdjacentGaps F.a H₀ w t := by
    intro r s he hp
    have h : 2*w^5 ≤ F.a.X s t - F.a.X r t := hd r s he hp
    linarith only [h]
  have hb' := (bandsMass_mono F.a F.d F.k ht'
    (right_mem_Icc.mpr (ht'.1.trans ht'.2)) ht'.2).trans hb
  have hgap := paired_velocity_gap hg hv ht' hb' hV hc hw hs hφ hf hd' hij hz hvel hv'
  let Q := fun x => bandDensity F.d.X F.d.m F.d.φ t x + bandDensity F.k.X F.k.m F.k.φ t x
  have hder : deriv (splitGap F.a w i j) t = F.v t (la j) - F.v t (la i) :=
    (((ht.1 j).sub (ht.1 i)).sub_const (2*w^5)).deriv
  change -(3/2) * (∫ z in (0:ℝ)..splitGap F.a w i j t, Q (F.a.X i t+w^5+z)) ≤
    deriv (splitGap F.a w i j) t
  rw [hder,intervalIntegral.integral_comp_add_left Q,add_zero,
    show F.a.X i t+w^5+splitGap F.a w i j t = F.a.X j t-w^5 by unfold splitGap; ring]
  exact hgap


end Split

structure Geometry (γ T : ℝ) (F : MeshRun (Fin L) κ ν N n H)
    (H₀ : ℝ → ℝ) (S : Finset κ) : Prop where
  signs : ∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0
  starts : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → meshWidth 0 N < |F.d.X i 0 - F.d.X j 0|
  horizon : H * √(meshWidth 0 N) ≤ 1/2
  principal : PrincipalMotion γ F S
  waves : WaveMotion γ F H₀
  launched : ∃ τ, LaunchRows γ T F H₀ S τ

theorem geometry_range (hT : 0 < T) (hg : 1 < γ) (hh : 0 ≤ H) (hc : IsCutProfile H₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ Ioc (0:ℝ) δ,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {r : Fin (10*N) ≃ ν} {S : Finset κ}
      {φ : ℝ → ℝ} {y : ν → ℝ},
    FiniteRun γ V T F H₀ φ r S y → Geometry γ T F H₀ S →
    TransportGeometry γ F H₀ S V (windowCoeff γ T) (16*contactCoeff γ T) := by
  obtain ⟨ε,hε,hu⟩ := uniform_columns hg (show reference γ 1 = 0 from rfl) hh
  obtain ⟨η,hη,hsmall⟩ := spend_threshold γ hT
  refine ⟨min (min ε η) (min (1/24) ((1/2)/(288*T))),by positivity,?_⟩
  intro V hv κ ν _ _ L N n F r S φ y f g
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hv.2
  obtain ⟨hε',hη'⟩ := le_min_iff.mp h₁
  obtain ⟨hv',hb⟩ := le_min_iff.mp h₂
  obtain ⟨τ,b⟩ := g.launched
  have hs := hsmall V ⟨hv.1,hη'⟩
  obtain ⟨hw,ho,hgaps⟩ := ordinary_window f b hg hc hh hT g.principal ⟨hv.1,hv'⟩ hs
  have hrem : 288*T*V ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 288*T)).mp hb
  have hk := stationary_quartic f b hg hc hh hT ⟨hv.1,by linarith⟩ hs hrem (hu V ⟨hv.1.le,hε'⟩)
  have hC := contactCoeff_pos hg hT
  obtain ⟨_,hb,htot⟩ := f.bounds hh hv.1 hT hs
  have hder := paired_split_differential hg f.motion htot (by linarith only [hv']) hc
    f.plan.small f.plan.kernel (fun i => (f.plan.left i).2) f.speed g.waves
    (fun i => (f.plan.left i).1) f.centers
  have hsplit := (f.speed.split_first hc f.plan.small hh g.horizon (by norm_num : (0:ℝ) ≤ 3/2)
    (by linarith only [hv'] : 8*(3/2)*V ≤ 1/2) hb.td hb.tk hder).2
  refine ⟨g.signs,g.starts,⟨hsplit,hgaps⟩,g.principal,g.waves,ho,hw,hk.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hv.1.le (by linarith) (by decide : 3 ≤ 4)) (by positivity)

theorem estimates_of_launches {C : ℝ} (hT : 0 < T)
    (hg : 1 < γ) (hh : 0 < H) (hc : IsCutProfile H₀)
    (hC : 0 < C) :
    ∃ δ A M K a : ℝ, 0 < δ ∧ 0 < A ∧ 0 < M ∧ 0 < K ∧ 0 < a ∧
      ∀ V ∈ Ioc (0:ℝ) δ, ∃ D : Test → ℝ,
      ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {N k n d : ℕ}
        {F : MeshRun (Fin d) κ ν k n H} {r : Fin (10*k) ≃ ν}
        {S : Finset κ} {y : ν → ℝ}
        {φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {W : Fin (10*k) → ℝ}
        {b σ h c G : ℝ},
      σ*b^3 ≤ 1 → FiniteRun γ V T F H₀ φ r S y →
      AssignedGrid γ F H₀ φ r y N z P W b σ C K a h c G →
      Geometry γ T F H₀ S →
      (∀ t ∈ Icc 0 H, Near 1 (reference γ) (A*V) (F.U t)) ∧
      EntropyBudget γ 1 H (reference γ) (A*V^3) F.U ∧
      TrialEstimate γ H (M*V) (reverseError (meshWidth 0 k) N 0) D F.U := by
  obtain ⟨ε,hε,hgeo⟩ := geometry_range hT hg hh.le hc
  obtain ⟨δ,A,M,K,a,hδ,hA,hM,hK,ha,hfin⟩ := Signed.estimates_of_grid hT
    (windowCoeff_pos γ hT) (by have := contactCoeff_pos hg hT; positivity : 0 < 16*contactCoeff γ T) hg hh hc hC
  refine ⟨min ε δ,A,M,K,a,lt_min hε hδ,hA,hM,hK,ha,?_⟩
  intro V hV
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hV.2
  obtain ⟨D,hD⟩ := hfin V ⟨hV.1,h₂⟩
  refine ⟨D,?_⟩
  intro κ ν _ _ N k n d F r S y φ z P W b σ h c G hscale f e g
  exact hD hscale f e (hgeo V ⟨hV.1,h₁⟩ f g)

section Seeds

/-- The paired launch positions are the actual common step-start positions.
The common probability law is required only for rows sending mass. -/
def FromSites (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ) (S : Finset κ)
    (J : Finset (Fin L)) (τ : κ → ℝ) (s x : ℝ) (Q : JointBook (Fin L) κ ν) : Prop :=
  let w := meshWidth 0 N
  issued Q ≠ 0 ∨ (∃ l, Q.amount l ≠ 0) →
  ∃ u ∈ Icc 0 H, s ∈ Ico u (u+w) ∧ ∃ m : ℕ, ∃ D : Fin m ↪ κ,
    ∃ A : Fin m → Fin L, ∃ e : Fin (Fintype.card S) ≃ S,
      1/(2*√w) ≤ (m:ℝ) ∧
      (∀ i, D i ∉ S ∧ τ (D i) = u ∧ |x - F.d.X (D i) u| ≤ √w) ∧
      (∀ i, A i ∈ J ∧ F.a.X (A i) u = F.d.X (D i) u) ∧
      let p := launchWeight H₀ w (fun j => F.d.X (D j) u) (fun j => F.d.X (e j) u)
      Q.w = sendSplit D p ∧ Q.u = sendSplit A p

theorem FromSites.candidates {J : Finset (Fin L)} {Q : JointBook (Fin L) κ ν}
    (h : FromSites F H₀ S J τ s x Q) (hi : issued Q ≠ 0) :
    Candidates F H₀ S τ s x Q.w := by
  obtain ⟨u,hu,hs,m,D,A,e,hsize,hsite,_,hp,_⟩ := h (Or.inl hi)
  exact ⟨u,hu,hs,m,D,e,hsize,hsite,hp⟩

private theorem member_of_send {α β : Type} [Fintype α] [DecidableEq β] {A : α → β} {p : α → ℝ} {i : β}
    (hn : sendSplit A p i ≠ 0) : ∃ j, A j = i := by
  by_contra! h
  exact hn (Finset.sum_eq_zero (fun j _ => by simp [atomSplit,h j]))

theorem FromSites.payer {J : Finset (Fin L)} {Q : JointBook (Fin L) κ ν}
    (h : FromSites F H₀ S J τ s x Q) (l : Fin L) (hl : l ∉ J) : Q.amount l = 0 := by
  by_contra hn
  obtain ⟨u,hu,hs,m,D,A,e,hsize,hsite,ha,_,hq⟩ := h (Or.inr ⟨l,hn⟩)
  have hne : Q.u l ≠ 0 := left_ne_zero_of_mul hn
  rw [hq] at hne
  obtain ⟨j,rfl⟩ := member_of_send hne
  exact hl (ha j).1

theorem FromSites.step {J : Finset (Fin L)} {Q : JointBook (Fin L) κ ν}
    (h : FromSites F H₀ S J τ s x Q)
    (hd : (∑ l, ∑ i, Q.yad l i) ≠ 0 → |x-y Q.dest| ≤ meshWidth 0 N/2) :
    Step F.a F.d Q y (meshWidth 0 N) s x := by
  refine ⟨hd,?_⟩
  intro hn
  have hh : issued Q ≠ 0 ∨ (∃ l, Q.amount l ≠ 0) := by
    rcases hn with h₁|⟨i,hi⟩
    · exact Or.inr h₁
    · exact Or.inl (right_ne_zero_of_mul hi)
  obtain ⟨u,hu,hs,m,D,A,e,hsize,hsite,ha,hd,hq⟩ := h hh
  refine ⟨u,hu,hs,?_,?_⟩
  · intro l hl
    have hne : Q.u l ≠ 0 := left_ne_zero_of_mul hl
    rw [hq] at hne
    obtain ⟨j,rfl⟩ := member_of_send hne
    rw [(ha j).2]
    exact (hsite j).2.2
  · intro i hi
    have hne : Q.w i ≠ 0 := left_ne_zero_of_mul hi
    rw [hd] at hne
    obtain ⟨j,rfl⟩ := member_of_send hne
    exact (hsite j).2.2

/-- A single fixed point, with no sign certificate on ad production,
no exact mass hypothesis and no assumed separation after launch. -/
structure SiteRun (γ V T : ℝ) (F : MeshRun (Fin L) κ ν N n H)
    (H₀ φ : ℝ → ℝ) (r : Fin (10*N) ≃ ν) (S : Finset κ)
    (y : ν → ℝ) (J : Finset (Fin L)) (τ : κ → ℝ) : Prop where
  motion : BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R
  plan : Shapes F.a F.d F.k y φ (meshWidth 0 N)
  speed : SharedSpeed F.a H₀ (meshWidth 0 N)
  rows : ∀ l, Measurable (fun z : ℝ × ℝ => (F.P z.1 z.2).rate l)
  obs : F.Observables γ
  bd : F.d.Balances (spaceRate F.P ∘ ld)
  bk : F.k.Balances (spaceRate F.P ∘ lk)
  initial : bandsMass F.a F.d F.k 0 ≤ V
  generators : MeshGenerators γ F H₀ S
  centers : ∀ᵐ t ∂dx H, CenterFlow F t
  continuous : ContinuousOn (Function.uncurry F.U) (Icc 0 H ×ˢ Icc (0:ℝ) 1)
  signs : ∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0
  starts : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → meshWidth 0 N < |F.d.X i 0 - F.d.X j 0|
  horizon : H * √(meshWidth 0 N) ≤ 1/2
  principal : PrincipalMotion γ F S
  waves : WaveMotion γ F H₀
  fine : meshWidth 0 N ≤ launchResolution (Fintype.card S)
  time : ∀ i ∉ S, τ i ∈ Icc 0 H
  sites : DistinctSites F S τ
  zero : ∀ i ∉ S, F.d.m i 0 = 0
  velocity : ∀ i ∉ S, ∀ᵐ t ∂volume.restrict (Icc (τ i) H),
    F.v t (ld i) = -acousticC γ (log (pressure γ (F.U t (F.d.X i t))))
      (entropy γ (F.U t (F.d.X i t)))
  weights : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x,
    ∃ Q : JointBook (Fin L) κ ν, ∃ Tad Tak Tkd,
      (F.P s x).rate = Q.jointRate ∧
      Q.JointRules (stateMatrix γ (reference γ) 0 0) T
        (F.a.labelDensity s x) (F.d.labelDensity s x) (F.k.labelDensity s x)
        (meshColumns γ F H₀ S s) Tad Tak Tkd ∧
      FromSites F H₀ S J τ s x Q ∧
      (∀ l i, Tad l i = 0 ∨ Tad l i = runMixB γ F s x (la l) (ld i)) ∧
      ((∑ l, ∑ i, Q.yad l i) ≠ 0 → |x-y Q.dest| ≤ meshWidth 0 N/2) ∧
      (x ∈ Ioo (0:ℝ) 1 → Targets γ F H₀ r s x Tad Tak Tkd)
  backwards : ∀ l ∈ J, ∀ t ∈ Icc 0 H,
    F.a.m l t = max (-(∫ s in t..H, spaceRate F.P (la l) s)) 0
  forwards : ∀ l ∉ J, ∀ t ∈ Icc 0 H,
    F.a.m l t = max (F.a.signedMass (spaceRate F.P ∘ la) l t) 0

variable {J : Finset (Fin L)} (u : SiteRun γ V T F H₀ φ r S y J τ)

include u in
theorem SiteRun.launched : LaunchRows γ T F H₀ S τ := by
  refine ⟨u.fine,u.time,u.sites,u.zero,u.velocity,?_⟩
  filter_upwards [u.weights] with t ht
  filter_upwards [ht] with x hx
  obtain ⟨Q,_,_,_,he,hj,hsite,hbr,_⟩ := hx
  exact ⟨Q,_,_,_,he,hj,hsite.candidates,hbr⟩

include u in
theorem SiteRun.physical :
    PhysicalRows γ (stateMatrix γ (reference γ) 0 0) T F H₀ r S y := by
  filter_upwards [u.weights] with t ht
  filter_upwards [ht] with x hx
  obtain ⟨Q,_,_,_,he,hj,hsite,_,hd,hbr⟩ := hx
  exact ⟨Q,_,_,_,he,hj,hsite.step hd,hbr⟩

private theorem density_close {ι : Type} {z : SpeedBand} {F : TrialBand ι z H}
    {i j : ι} {x : ℝ} (hk : IsLeafKernel φ) (hw : 0 < w)
    (hf : ∀ l, F.φ l = leafShape φ (w^5))
    (hq : F.labelDensity t x i * F.labelDensity t x j ≠ 0) :
    |F.X j t - F.X i t| < 2*w^5 := by
  have h (l) (h' : F.labelDensity t x l ≠ 0) : |x - F.X l t| < w^5 := by
    by_contra! hn
    exact h' (by rw [TrialBand.labelDensity,hf,leafShape_zero hk (pow_pos hw _) hn,mul_zero])
  have hi := abs_lt.mp (h i (left_ne_zero_of_mul hq))
  have hj := abs_lt.mp (h j (right_ne_zero_of_mul hq))
  rw [abs_lt]
  constructor <;> linarith only [hi,hj]

include u in
theorem SiteRun.rate_int (hT : 0 < T) (l : Labels (Fin L) κ ν) :
    IntegrableOn (spaceRate F.P l) (Icc 0 H) := by
  have h₀ : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  have hi : Integrable (fun z : ℝ × ℝ => (F.P z.1 z.2).rate l)
      ((volume.restrict (Icc 0 H)).prod volume) := by
    apply integrable_of_iterated_bound (u.rows l).aestronglyMeasurable
      ((((F.a.band_product_integrable F.d).add (F.a.band_product_integrable F.k)).add
        (F.k.band_product_integrable F.d)).const_mul (spendCoeff (stateMatrix γ (reference γ) 0 0) T))
    filter_upwards [u.physical.cost,ae_restrict_mem measurableSet_Icc] with t ht ht'
    filter_upwards [ht] with x hx
    have hcost := hx.cost h₀ hT.le (F.a.density_pos ht' x)
      (F.d.density_pos ht' x) (F.k.density_pos ht' x)
    exact (Finset.single_le_sum (f := fun j => |(F.P t x).rate j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ l)).trans hcost
  exact hi.integral_prod_left

include u in
theorem SiteRun.ba (hh : 0 ≤ H) (hT : 0 < T) : F.a.Balances (spaceRate F.P ∘ la) := by
  refine ⟨fun l => u.rate_int hT (la l),fun l t ht => ?_⟩
  have he : F.a.m l t = F.a.signedMass (spaceRate F.P ∘ la) l t := by
    have ha0 : ∀ᵐ s ∂volume.restrict (Icc 0 H), F.a.m l s = 0 →
        spaceRate F.P (la l) s ≤ 0 ∧ (l ∉ J → spaceRate F.P (la l) s = 0) := by
      filter_upwards [u.weights,ae_restrict_mem measurableSet_Icc] with s hrows hmem
      intro hzero
      have hx : ∀ᵐ x, (F.P s x).rate (la l) ≤ 0 ∧ (l ∉ J → (F.P s x).rate (la l) = 0) := by
        filter_upwards [hrows] with x hx
        obtain ⟨Q,_,_,_,heq,he,hsite,_⟩ := hx
        have ha := F.a.density_pos hmem x
        have hd := F.d.density_pos hmem x
        have hk := F.k.density_pos hmem x
        have hz : ¬ 0 < F.a.labelDensity s x l := by simp [TrialBand.labelDensity,hzero]
        have had (j : κ) : Q.ad l j = 0 := by
          by_contra h
          exact hz ((he.ad l j).inputs_pos (Or.inl rfl) (ha l) (hd j) (Or.inl h)).1
        have hak (j : ν) : Q.ak l j = 0 := by
          by_contra h
          exact hz ((he.ak l j).inputs_pos (Or.inl rfl) (ha l) (hk j) (Or.inl h)).1
        rw [heq,JointBook.left,show Q.gain l = 0 by simp [JointBook.gain,had,hak],zero_sub]
        exact ⟨neg_nonpos.mpr (he.amount_nonneg hd hk l),fun h => by rw [hsite.payer l h,neg_zero]⟩
      exact ⟨integral_nonpos_of_ae (hx.mono fun _ h => h.1),fun h =>
        integral_eq_zero_of_ae (hx.mono fun _ hz => hz.2 h)⟩
    by_cases hl : l ∈ J
    · exact exact_backward (u.rate_int hT (la l)) (u.backwards l hl)
        (ha0.mono fun _ h h' => (h h').1) t ht
    · exact exact_forward (u.rate_int hT (la l)) (F.a.pos l 0 (left_mem_Icc.mpr hh))
        (u.forwards l hl) (ha0.mono fun _ h h' => ((h h').2 hl).ge) t ht
  unfold TrialBand.signedMass at he
  rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc] at he
  rw [← he,max_eq_left (F.a.pos l t ht)]

include u in
theorem SiteRun.finite (hg : 1 < γ) (hc : IsCutProfile H₀) (hh : 0 ≤ H) (hT : 0 < T)
    (hv : V ∈ Ioc (0:ℝ) (1/24))
    (hs : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1)
    (hcontrol : UniformColumns γ H V (reference γ)) : FiniteRun γ V T F H₀ φ r S y := by
  have h₀ : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  have ht := spend_of_rows u.physical.cost h₀ hT.le (u.ba hh hT) u.bd u.bk u.rows
  have he := ht.total hv.1 h₀ hT.le hs u.initial H (right_mem_Icc.mpr hh)
  have hb := TrialBand.band_bounds _ _ _ hh hv.1 hs he
  have htot : bandsMass F.a F.d F.k H ≤ 2*V := by
    unfold bandsMass
    linarith only [he,mul_lt_mul_of_pos_right hs hv.1]
  have hsys := u.motion.preliminary (right_mem_Icc.mpr hh) hv.1 htot
  have hder := paired_split_differential hg u.motion htot (by linarith only [hv.2]) hc
    u.plan.small u.plan.kernel (fun i => (u.plan.left i).2) u.speed u.waves
    (fun i => (u.plan.left i).1) u.centers
  have hsplit := (u.speed.split_first hc u.plan.small hh u.horizon (by norm_num : (0:ℝ) ≤ 3/2)
    (by linarith only [hv.2] : 8*(3/2)*V ≤ 1/2) hb.td hb.tk hder).2
  obtain ⟨hl,hstart⟩ := motion_and_starts u.launched u.plan.small.1 u.bd hc
  have hgap := (window_gaps hl hg u.motion u.plan u.principal u.centers hb hv.2 hstart).1
  refine ⟨u.motion,u.plan,u.speed,u.rows,u.obs,?_,u.bd,u.bk,u.initial,u.generators,
    u.centers,u.continuous,?_,?_⟩
  · refine ⟨J,u.backwards,u.forwards,?_⟩
    filter_upwards [u.weights,ae_restrict_mem measurableSet_Icc] with t hr hmem
    obtain ⟨hcol,_⟩ := hcontrol (right_mem_Icc.mpr hh) hsys t hmem
    have hmt := (bandsMass_mono F.a F.d F.k hmem (right_mem_Icc.mpr hh) hmem.2).trans htot
    filter_upwards [hr] with x hx
    obtain ⟨Q,_,_,_,heq,hj,hsite,hbr,hd,hact⟩ := hx
    exact ⟨Q,_,_,_,heq,hj,hsite.step hd,hact,fun l i =>
      (ad_contact hg hc hT hmem ⟨hv.1.le,by linarith [hv.2]⟩ hmt u.motion hcol hj
        (fun h => (hsite.candidates h).no_principal) hbr l i).1,hsite.payer⟩
  · intro t hmem x l j hq
    right
    rw [u.generators.left t hmem l,u.generators.left t hmem j,
      u.speed.blend_overlap hc u.plan.small u.horizon u.plan.kernel (fun i => (u.plan.left i).2)
        hmem (hsplit t hmem) hq]
  · intro t hmem x i j hq
    right
    by_cases heq : i = j
    · rw [heq]
    let w := meshWidth 0 N
    have hw : 0 < w := u.plan.small.1
    have hw' : w^5 ≤ w*(1/16)^4 := by
      rw [show w^5 = w*w^4 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le u.plan.small.2 4) hw.le
    have hn : |F.d.X j t - F.d.X i t| < 2*w^5 :=
      density_close u.plan.kernel hw (fun j => (u.plan.right j).2) hq
    have hm (a b : κ) (ha : a ∉ S) (hb : b ∈ S) (hq' : F.d.labelDensity t x a ≠ 0) :
        2*w^5 ≤ |F.d.X a t - F.d.X b t| := by
      have hmass : 0 < F.d.m a t :=
        lt_of_le_of_ne (F.d.pos a t hmem) (Ne.symm (left_ne_zero_of_mul hq'))
      have h : (w-w^5)/2 ≤ |F.d.X a t - (F.d.X b t - w^5)| := hgap t hmem a ha hmass b hb
      rw [show F.d.X a t - (F.d.X b t - w^5) = F.d.X a t - F.d.X b t + w^5 by ring] at h
      have hl := h.trans (abs_add_le _ _)
      rw [abs_of_pos (pow_pos hw _)] at hl
      linarith only [hw,hw',hl]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · have hinit : w < |launchEdge F S j 0 - launchEdge F S i 0| := by
          simpa [launchEdge,hi,hj] using u.starts j hj i hi (Ne.symm heq)
        have hz := window_separated hl hg u.motion u.plan u.principal u.centers hb hv.2
          (left_mem_Icc.mpr hh) j i (Or.inl hj) (Or.inl hi)
          ((sub_le_self w (pow_nonneg hw.le 5)).trans hinit.le) t hmem
        have hdist : w/2 ≤ |F.d.X j t - F.d.X i t| := by
          simpa [launchEdge,hi,hj] using (div_le_div_of_nonneg_right hinit.le
            (by norm_num : (0:ℝ) ≤ 2)).trans hz
        linarith only [hw,hw',hn,hdist]
      exact (hn.not_ge (hm j i hj hi (right_ne_zero_of_mul hq))).elim
    by_cases hj : j ∈ S
    · rw [abs_sub_comm] at hn
      exact (hn.not_ge (hm i j hi hj (left_ne_zero_of_mul hq))).elim
    rw [u.generators.right t hmem i,u.generators.right t hmem j,ite_eq_right hi,ite_eq_right hj]

end Seeds

/-- All rate and geometry witnesses refer to the same solved rows,
including the launch-time averages, projected targets and clipped
terminal-value mass updates. No weak residual is postulated. -/
theorem estimates_of_sites {C : ℝ} (hT : 0 < T)
    (hg : 1 < γ) (hh : 0 < H) (hc : IsCutProfile H₀)
    (hC : 0 < C) :
    ∃ δ A M K a : ℝ, 0 < δ ∧ 0 < A ∧ 0 < M ∧ 0 < K ∧ 0 < a ∧
      ∀ V ∈ Ioc (0:ℝ) δ, ∃ D : Test → ℝ,
      ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {N k n d : ℕ}
        {F : MeshRun (Fin d) κ ν k n H} {r : Fin (10*k) ≃ ν}
        {S : Finset κ} {y : ν → ℝ} {J : Finset (Fin d)} {τ : κ → ℝ}
        {φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {W : Fin (10*k) → ℝ}
        {b σ h c G : ℝ},
      σ*b^3 ≤ 1 → SiteRun γ V T F H₀ φ r S y J τ →
      AssignedGrid γ F H₀ φ r y N z P W b σ C K a h c G →
      (∀ t ∈ Icc 0 H, Near 1 (reference γ) (A*V) (F.U t)) ∧
      EntropyBudget γ 1 H (reference γ) (A*V^3) F.U ∧
      TrialEstimate γ H (M*V) (reverseError (meshWidth 0 k) N 0) D F.U := by
  obtain ⟨ε,hε,hu⟩ := uniform_columns hg (show reference γ 1 = 0 from rfl) hh.le
  obtain ⟨η,hη,hsmall⟩ := spend_threshold γ hT
  obtain ⟨δ,A,M,K,a,hδ,hA,hM,hK,ha,hfin⟩ := estimates_of_launches hT hg hh hc hC
  refine ⟨min (min ε η) (min (1/24) δ),A,M,K,a,by positivity,hA,hM,hK,ha,?_⟩
  intro V hV
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hV.2
  obtain ⟨hε',hη'⟩ := le_min_iff.mp h₁
  obtain ⟨hv',hδ'⟩ := le_min_iff.mp h₂
  obtain ⟨D,hD⟩ := hfin V ⟨hV.1,hδ'⟩
  refine ⟨D,?_⟩
  intro κ ν _ _ N k n d F r S y J τ φ z P W b σ h c G hscale u e
  have hf := u.finite hg hc hh.le hT ⟨hV.1,hv'⟩
    (hsmall V ⟨hV.1,hη'⟩) (hu V ⟨hV.1.le,hε'⟩)
  exact hD hscale hf e ⟨u.signs,u.starts,u.horizon,u.principal,u.waves,τ,u.launched⟩

end Glass.Reverse12.Weighted

