import Paper.Sections.LaunchGapEdge
import Paper.Sections.OrdinaryCost

/-! §8.3. An ordinary centre follows the acoustic speed after launch,
including the part of that interval on which its mass is zero. -/
noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace Glass
variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {p : State} {y : ν → ℝ} {J : Finset (Fin L)} {O : Finset κ} {φ : ℝ → ℝ} {τ : κ → ℝ}

structure LaunchMotion (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (S : Finset κ) (τ : κ → ℝ) :
    Prop where
  time : ∀ i ∉ S, τ i ∈ Icc 0 H
  silent : ∀ i ∉ S, ∀ t ∈ Icc 0 H, t < τ i → F.d.m i t = 0
  velocity : ∀ i ∉ S, ∀ᵐ t ∂volume.restrict (Icc (τ i) H),
    F.v t (ld i) = -acousticC γ (log (pressure γ (F.U t (F.d.X i t))))
      (entropy γ (F.U t (F.d.X i t)))

omit [Fintype κ] [Fintype ν] in
theorem LaunchMotion.started (hl : LaunchMotion γ F S τ) {i : κ} (hi : i ∉ S)
    {t : ℝ} (ht : t ∈ Icc 0 H) (hm : 0 < F.d.m i t) : τ i ≤ t :=
  le_of_not_gt fun h => hm.ne' (hl.silent i hi t ht h)

omit [Fintype ν] in
theorem LaunchMotion.ordinarySpeed (hl : LaunchMotion γ F S τ) : OrdinarySpeed γ F S := by
  apply ae_all_iff.mpr
  intro i
  by_cases hi : i ∈ S
  · exact Filter.Eventually.of_forall fun t h => False.elim (Finset.mem_compl.mp h hi)
  have hv := (ae_restrict_iff' measurableSet_Icc).mp (hl.velocity i hi)
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hv] with t ht he
  exact fun _ hm => he ⟨hl.started hi ht hm,ht.2⟩

omit [Fintype κ] [Fintype ν] in
theorem LaunchMotion.derivative (hl : LaunchMotion γ F S τ)
    (hp : PrincipalMotion γ F S) (hf : ∀ᵐ t ∂dx H, CenterFlow F t)
    {s : ℝ} (hs : s ∈ Icc 0 H) (i : κ) (hi : i ∈ S ∨ τ i ≤ s) :
    ∀ᵐ t ∂volume.restrict (Icc s H), HasDerivAt (F.d.X i) (launchVelocity γ F S i t) t := by
  have hsub : Icc s H ⊆ Icc 0 H := Icc_subset_Icc_left hs.1
  by_cases h : i ∈ S
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hp ⟨i,h⟩)] with t ht
    simpa only [launchVelocity,launchEdge,ite_eq_left h,waveModulus,neg_zero,exp_zero,
      mul_one,one_mul,neg_mul] using ht
  rw [dx,restrict_Ioo_eq_restrict_Icc] at hf
  have hsub' : Icc s H ⊆ Icc (τ i) H := Icc_subset_Icc_left (hi.resolve_left h)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hf,
    ae_restrict_of_ae_restrict_of_subset hsub' (hl.velocity i h)] with t ht hv
  have hd := ht.2 i
  rw [hv] at hd
  simpa [launchVelocity,launchEdge,h,waveModulus] using hd

theorem LaunchMotion.separated (hl : LaunchMotion γ F S τ) (hg : 1 < γ)
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (ha : MeshAssignments F.a F.d F.k F.P y J O φ (meshWidth 0 N) F.τ F.y)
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
    exact fun h => ⟨_,_,h₁'.1,h₂'.1,h₁'.2,h₂'.2,launch_edge_evolution hm ha hb (hsub hu) l k h⟩
  intro t ht
  rcases le_total (launchEdge F S i s) (launchEdge F S j s) with hle|hle
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)] at hd ⊢
    rw [abs_sub_comm (launchEdge F S i t)]
    exact (order i j hi hj hd t ht).trans (le_abs_self _)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hd ⊢
  exact (order j i hj hi hd t ht).trans (le_abs_self _)

end Glass
