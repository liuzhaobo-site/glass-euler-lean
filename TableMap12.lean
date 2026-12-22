import Candidate12

/-! The sweep count uses the same paired 24N-column table as the pointwise
routing. The number of assigned targets is the product of principal labels
and mesh cells. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ} {p : State}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

section Sweep

def routeResolution (H : ℝ) (P : ℕ) : ℝ :=
  min (launchResolution P) ((1/(100*(H+2)))^2)

theorem eventually_resolved (hH : 0 ≤ H) (P : ℕ) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ meshWidth 0 N ≤ routeResolution H P := by
  have hw : Tendsto (fun N : ℕ => meshWidth 0 N) atTop (𝓝 0) := by
    simpa [meshWidth] using (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 8))
  have hp : 0 < routeResolution H P := by
    unfold routeResolution
    exact lt_min (launchResolution_pos P) (by positivity)
  filter_upwards [eventually_gt_atTop 0,hw.eventually (gt_mem_nhds hp)] with N hN h
  exact ⟨hN,h.le⟩

omit [Fintype κ] in
theorem Schedule.card (M : Schedule H N S J) (e : ↥(Jᶜ) ≃ S × Fin (10*N)) :
    L = Fintype.card S * (10*N) + ⌈H/meshWidth 0 N⌉₊ * (24*N) := by
  have h₁ := Fintype.card_congr e
  have h₂ := Fintype.card_congr M.a
  simp only [LaunchSlot,LaunchBatch,Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at h₁ h₂
  rw [Fintype.card_coe,← h₁,h₂,Finset.card_compl_add_card,Fintype.card_fin]

omit [Fintype κ] in
theorem Schedule.bounds (M : Schedule H N S J) (e : ↥(Jᶜ) ≃ S × Fin (10*N))
    (hH : 0 ≤ H) (hN : 0 < N)
    (hf : meshWidth 0 N ≤ routeResolution H (Fintype.card S)) :
    let w := meshWidth 0 N
    H*√w ≤ 1/2 ∧ L*w^2 ≤ 3*(H+2) ∧ L*w^3 ≤ 1/16 := by
  let w := meshWidth 0 N
  let P := Fintype.card S
  have hw : 0 < w := mesh_width_pos _ hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have he : (N:ℝ)*w = 1/8 := by
    unfold w meshWidth
    push_cast
    field_simp
    ring
  unfold routeResolution at hf
  obtain ⟨hf₁,hf₂⟩ := le_min_iff.mp hf
  have h₁ : √w * (20*((P:ℝ)+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (sqrt_le_iff.mpr ⟨by positivity,hf₁⟩)
  have h₂ : √w * (100*(H+2)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (sqrt_le_iff.mpr ⟨by positivity,hf₂⟩)
  have hu : √w ≤ 1 := by linarith [show 0 ≤ √w*H by positivity]
  have hw' : w ≤ √w := by
    simpa [Real.mul_self_sqrt hw.le] using mul_le_mul_of_nonneg_right hu (sqrt_nonneg w)
  have hp : (P:ℝ)*w ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ (P:ℝ)))
    linarith [sqrt_nonneg w]
  have ht : (⌈H/w⌉₊:ℝ)*w ≤ H+1 := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hH hw.le)).le hw.le
    rw [add_mul,div_mul_cancel₀ _ hw.ne',one_mul] at h
    linarith
  have hl : (L:ℝ) = (P:ℝ)*(10*N)+(⌈H/w⌉₊:ℝ)*(24*N) := by exact_mod_cast M.card e
  have hb : (L:ℝ)*w^2 ≤ 3*(H+2) := by
    calc
      _ = (N*w) * (10*(P*w) + 24*((⌈H/w⌉₊:ℝ)*w)) := by rw [hl]; ring
      _ ≤ _ := by rw [he]; linarith
  refine ⟨by change H*√w ≤ _; linarith [sqrt_nonneg w],hb,?_⟩
  change (L:ℝ)*w^3 ≤ _
  rw [pow_succ,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hb hw.le).trans
  apply (mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ 3*(H+2))).trans
  linarith

theorem Schedule.swept (M : Schedule H N S J) (e : ↥(Jᶜ) ≃ S × Fin (10*N))
    (hH : 0 ≤ H) (hN : 0 < N)
    (hf : meshWidth 0 N ≤ routeResolution H (Fintype.card S))
    (ha : F.a.total H ≤ 2*V) (hd : F.d.total H ≤ 2*V) (hk : F.k.total H ≤ 2*V) :
    let w := meshWidth 0 N
    let E := fun t => 4*F.a.total t*(sweptCost F.a F.d w t + sweptCost F.a F.k w t)
    IntegrableOn E (Ioo 0 H) ∧
      (∫ t in Ioo 0 H, E t) ≤ 256*(3*(H+2))*w^2*V^2 :=
  swept_count F.a F.d F.k hH (M.bounds e hH hN hf).2.1 ha hd hk

theorem Schedule.shared (M : Schedule H N S J) (e : ↥(Jᶜ) ≃ S × Fin (10*N))
    (hH : 0 ≤ H) (hN : 0 < N)
    (hf : meshWidth 0 N ≤ routeResolution H (Fintype.card S))
    (hc : IsCutProfile H₀) (ho : Monotone (fun i => F.a.X i 0))
    (hv : WaveMotion γ F H₀) (hflow : ∀ᵐ t ∂dx H, CenterFlow F t) :
    SharedSpeed F.a H₀ (meshWidth 0 N) := by
  refine ⟨ho,(M.bounds e hH hN hf).2.2,?_⟩
  unfold dx at hflow
  rw [restrict_Ioo_eq_restrict_Icc] at hflow
  intro l j
  filter_upwards [hv,hflow] with t ht hd
  intro hp
  have hself := (group_equivalence hc (mesh_width_pos 0 hN) (fun i => F.a.X i 0) t).refl l
  rw [(hd.1 j).deriv,(hd.1 l).deriv]
  exact (ht l ⟨j,hp⟩).trans (ht l ⟨l,hself⟩).symm

end Sweep

section Motion

/-- The ancillary coordinates of an ordinary d trajectory before its
launch are integrated at virtual speed -1. Only the post-launch integral
is used in the physical model. -/
structure PathUpdates (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (M : Schedule H N S J) :
    Prop where
  stamp : ∀ l, F.τ l ∈ Icc 0 H
  assign : ∀ b : LaunchSlot H N,
    F.τ (M.a b) = launchTime b.1 ∧ F.y (M.a b) = launchCenter N b.2
  right : ∀ l, ∀ t ∈ Icc 0 H,
    F.a.X l t = F.y l + ∫ s in (F.τ l)..t, F.v s (la l)
  left : ∀ i, ∀ t ∈ Icc 0 H, F.d.X i t =
    (if i ∈ S then F.d.X i 0 else M.d.center i) +
      ∫ s in (M.d.time i)..t, F.v s (ld i)
  before : ∀ i ∉ S, ∀ t ∈ Ico 0 (M.d.time i), F.v t (ld i) = -1
  principal : ∀ i : S, ∀ᵐ t ∂volume.restrict (Icc 0 H),
    let u := F.U t (F.d.X i t - (meshWidth 0 N)^5)
    F.v t (ld i) = -acousticC γ (log (pressure γ u)) (entropy γ u) * chi γ (-(F.d.m i t))

omit [Fintype κ] [Fintype ν] in
theorem PathUpdates.anchored (u : PathUpdates γ F M) (hw : 0 < meshWidth 0 N) :
    M.Anchored F := by
  constructor
  · intro i hi t ht
    simpa only [ite_eq_right hi] using u.left i t
      ⟨(M.d.time_mem hw hi).1.trans ht.1,ht.2⟩
  · intro b t ht
    rw [u.right _ _ ht,(u.assign b).1,(u.assign b).2]

omit [Fintype κ] [Fintype ν] in
theorem PathUpdates.virtual (u : PathUpdates γ F M) (hw : 0 < meshWidth 0 N)
    {i : κ} (hi : i ∉ S) {t : ℝ} (ht : t ∈ Icc 0 H) :
    F.d.X i t = launchD (M.d.time i) (M.waiting F i) t := by
  rcases le_total (M.d.time i) t with h|h
  · rw [launchD_after h,Schedule.waiting,max_eq_left h]
  rw [launchD_before h,Schedule.waiting_eq (u.anchored hw) hw hi le_rfl,
    u.left i t ht,ite_eq_right hi,intervalIntegral.integral_symm]
  have he : (∫ s in t..M.d.time i, F.v s (ld i)) = ∫ _ in t..M.d.time i, (-1:ℝ) := by
    rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne (M.d.time i))] with s hs hn
    exact u.before i hi s ⟨ht.1.trans hs.1.le,lt_of_le_of_ne hs.2 hn⟩
  rw [he,intervalIntegral.integral_const,smul_eq_mul]
  ring

private theorem path_flow {X v : ℝ → ℝ} {c a : ℝ} (hH : 0 ≤ H)
    (ha : a ∈ Icc 0 H) (hm : Measurable v) (hb : ∀ t ∈ Icc 0 H, |v t| ≤ 2)
    (he : ∀ t ∈ Icc 0 H, X t = c + ∫ r in a..t, v r) :
    ∀ᵐ t ∂dx H, HasDerivAt X (v t) t := by
  have hi : IntervalIntegrable v volume 0 H := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mpr
    apply (integrableOn_const (μ := volume) (s := Icc (0:ℝ) H)
      (C := (2:ℝ)) (by simp)).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa using hb t ht
  filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioo] with t hd ht
  rw [uIcc_of_le hH] at hd
  apply ((hd (Ioo_subset_Icc_self ht) a ha).const_add c).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact he s (Ioo_subset_Icc_self hs)

theorem PathUpdates.flow (u : PathUpdates γ F M) (hH : 0 ≤ H)
    (hw : 0 < meshWidth 0 N)
    (hm : F.Observables γ)
    (hb : BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R) :
    ∀ᵐ t ∂dx H, CenterFlow F t := by
  apply Eventually.and
  · exact ae_all_iff.mpr fun l => path_flow hH (u.stamp l) (hm.vel (la l))
      (fun t ht => hb.speed t ht _) (u.right l)
  · apply ae_all_iff.mpr
    intro i
    have hi : M.d.time i ∈ Icc 0 H := by
      by_cases h : i ∈ S
      · simpa [LaunchTable.time,h] using left_mem_Icc.mpr hH
      exact Ico_subset_Icc_self (M.d.time_mem hw h)
    exact path_flow hH hi (hm.vel (ld i)) (fun t ht => hb.speed t ht _) (u.left i)

omit [Fintype κ] [Fintype ν] in
theorem PathUpdates.principal_motion (u : PathUpdates γ F M)
    (hf : ∀ᵐ t ∂dx H, CenterFlow F t) : PrincipalMotion γ F S := by
  unfold dx at hf
  rw [restrict_Ioo_eq_restrict_Icc] at hf
  intro i
  filter_upwards [u.principal i,hf] with t he ht
  have hd := ht.2 i
  dsimp only at he
  rw [he] at hd
  exact hd

end Motion

section Integrals

abbrev plane := (volume : Measure ℝ).prod (volume : Measure ℝ)

/-- A moving time window permits both forward accumulation and backward
charges. Continuity holds jointly in the trial parameter and both endpoints,
including degenerate intervals. -/
theorem continuous_packet {A : Type} [TopologicalSpace A] [FirstCountableTopology A]
    {f : A → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hm : ∀ a, Measurable (f a))
    (hb : ∀ a, ∀ᵐ z ∂plane, |f a z| ≤ g z)
    (hg : Integrable g plane)
    (hf : ∀ a, ∀ᵐ z ∂plane, ContinuousAt (fun b => f b z) a) :
    Continuous (fun p : A × ℝ × ℝ => ∫ z : ℝ × ℝ,
      (if z.1 ∈ Icc p.2.1 p.2.2 then f p.1 z else 0) ∂plane) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine continuousAt_of_dominated ?_ ?_ hg ?_
  · exact Eventually.of_forall fun a => (Measurable.ite (measurable_fst measurableSet_Icc)
      (hm a.1) measurable_const).aestronglyMeasurable
  · apply Eventually.of_forall
    intro a
    filter_upwards [hb a.1] with z hz
    rw [Real.norm_eq_abs]
    split
    · exact hz
    · simpa using (abs_nonneg _).trans hz
  · have hne (u : ℝ) : ∀ᵐ z ∂plane, z.1 ≠ u :=
      Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne u)
    filter_upwards [hf p.1,hne p.2.1,hne p.2.2] with z hz h₁ h₂
    have hle : ∀ᶠ a : A × ℝ × ℝ in 𝓝 p, a.2.1 ≤ z.1 ↔ p.2.1 ≤ z.1 := by
      have h : Continuous (fun a : A × ℝ × ℝ => a.2.1) := continuous_snd.fst
      rcases lt_or_gt_of_ne h₁ with hl|hl
      · filter_upwards [h.continuousAt (lt_mem_nhds hl)] with a ha
        exact iff_of_false (not_le_of_gt ha) (not_le_of_gt hl)
      · filter_upwards [h.continuousAt (gt_mem_nhds hl)] with a ha
        exact iff_of_true (le_of_lt ha) hl.le
    have hur : ∀ᶠ a : A × ℝ × ℝ in 𝓝 p, z.1 ≤ a.2.2 ↔ z.1 ≤ p.2.2 := by
      have h : Continuous (fun a : A × ℝ × ℝ => a.2.2) := continuous_snd.snd
      rcases lt_or_gt_of_ne h₂ with hl|hl
      · filter_upwards [h.continuousAt (lt_mem_nhds hl)] with a ha
        exact iff_of_true (le_of_lt ha) hl.le
      · filter_upwards [h.continuousAt (gt_mem_nhds hl)] with a ha
        exact iff_of_false (not_le_of_gt ha) (not_le_of_gt hl)
    have hmem : ∀ᶠ a : A × ℝ × ℝ in 𝓝 p, z.1 ∈ Icc a.2.1 a.2.2 ↔ z.1 ∈ Icc p.2.1 p.2.2 :=
      (hle.and hur).mono fun _ h => and_congr h.1 h.2
    by_cases hi : z.1 ∈ Icc p.2.1 p.2.2
    · exact (hz.comp (x:=p) continuous_fst.continuousAt).congr
        (hmem.mono fun _ h => (ite_eq_left (h.mpr hi)).symm)
    · exact (continuousAt_const (y := (0:ℝ))).congr
        (hmem.mono fun _ h => (ite_eq_right (mt h.mp hi)).symm)

namespace Schedule

variable (M : Schedule H N S J)

def share (e : Fin L ⊕ κ) (hN : 0 < N) (H₀ : ℝ → ℝ) (Y : κ → ℝ → ℝ) (z : ℝ × ℝ) :=
  Sum.elim (M.routing hN H₀ Y z).1 (M.routing hN H₀ Y z).2 e

omit [Fintype κ] in
theorem measurable_share (e : Fin L ⊕ κ) (hN : 0 < N) (H₀ : ℝ → ℝ) (Y : κ → ℝ → ℝ) :
    Measurable (M.share e hN H₀ Y) := by
  cases e with
  | inl l => exact (measurable_pi_apply l).comp (M.measurable_routing hN H₀ Y).fst
  | inr i => exact (measurable_pi_apply i).comp (M.measurable_routing hN H₀ Y).snd

theorem share_le (e : Fin L ⊕ κ) (hN : 0 < N) (hc : IsCutProfile H₀)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S)) (Y : κ → ℝ → ℝ)
    (z : ℝ × ℝ) : |M.share e hN H₀ Y z| ≤ 1 := by
  by_cases hs : z.1 ∈ Ico 0 H
  · obtain ⟨j,hj⟩ := launchTime_step (mesh_width_pos 0 hN) hs
    let p := M.routing hN H₀ Y z
    have hp : FullSplit p.1 ∧ FullSplit p.2 := by
      unfold p
      rw [M.routing_step hN H₀ Y hs hj]
      by_cases hx : InGate H z.1 z.2
      · rw [allocAt,ite_eq_left hx]
        let W := fun i => Y ((Fintype.equivFin S).symm i) (launchTime j)
        have hq := ((pool_law hc (mesh_width_pos 0 hN) hf hj hx).2 W).2.1
        exact ⟨send_full _ hq,send_full _ hq⟩
      · rw [allocAt,ite_eq_right hx]
        exact ⟨atom_full _,atom_full _⟩
    have h {ι : Type} [Fintype ι] {f : ι → ℝ} (h : FullSplit f) (i : ι) : |f i| ≤ 1 := by
      rw [abs_of_nonneg (h.1 i)]
      exact (Finset.single_le_sum (f:=f) (fun i _ => h.1 i) (Finset.mem_univ i)).trans h.2.le
    cases e with
    | inl l => exact h hp.1 l
    | inr i => exact h hp.2 i
  · cases e <;> simp [share,routing,hs]

theorem integrated_share {A : Type} [TopologicalSpace A] [FirstCountableTopology A]
    (e : Fin L ⊕ κ) (hN : 0 < N) (hc : IsCutProfile H₀)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    {Y : A → κ → ℝ → ℝ} (hY : Continuous Y)
    {f : A → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hm : ∀ a, Measurable (f a))
    (hb : ∀ a, ∀ᵐ z ∂plane, |f a z| ≤ g z)
    (hg : Integrable g plane)
    (hcont : ∀ a, ∀ᵐ z ∂plane, ContinuousAt (fun b => f b z) a) :
    Continuous (fun p : A × ℝ × ℝ => ∫ z : ℝ × ℝ,
      (if z.1 ∈ Icc p.2.1 p.2.2 then M.share e hN H₀ (Y p.1) z * f p.1 z else 0) ∂plane) := by
  apply continuous_packet (f := fun a z => M.share e hN H₀ (Y a) z * f a z)
    (fun a => (M.measurable_share e hN H₀ _).mul (hm a)) _ hg
  · intro a
    filter_upwards [hcont a] with z hz
    have hu := (M.continuous_routing hN hc hf z).comp hY
    cases e with
    | inl l => exact ((continuous_apply l).comp hu.fst).continuousAt.mul hz
    | inr i => exact ((continuous_apply i).comp hu.snd).continuousAt.mul hz
  · intro a
    filter_upwards [hb a] with z hz
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (M.share_le e hN hc hf (Y a) z)).trans hz

end Schedule
end Integrals

section Clipped

variable {A : Type} [TopologicalSpace A] [FirstCountableTopology A]

/-- Exceptional cut sets may depend on the base trial. -/
structure Packet (f : A → ℝ × ℝ → ℝ) (g : ℝ × ℝ → ℝ) : Prop where
  meas : ∀ a, Measurable (f a)
  bound : ∀ a, ∀ᵐ z ∂plane, |f a z| ≤ g z
  dom : Integrable g plane
  cont : ∀ a, ∀ᵐ z ∂plane, ContinuousAt (fun b => f b z) a

variable {f q : A → ℝ × ℝ → ℝ} {g k : ℝ × ℝ → ℝ} {Y : A → κ → ℝ → ℝ}

theorem Packet.integral (h : Packet f g) :
    Continuous (fun p : A × ℝ × ℝ =>
      ∫ s in Icc p.2.1 p.2.2, ∫ x, f p.1 (s,x)) := by
  convert continuous_packet h.meas h.bound h.dom h.cont using 1
  funext p
  have hi : Integrable (f p.1) plane :=
    h.dom.mono' (h.meas _).aestronglyMeasurable (by simpa using h.bound p.1)
  let D := Icc p.2.1 p.2.2 ×ˢ (Set.univ : Set ℝ)
  have he : (fun z : ℝ × ℝ => if z.1 ∈ Icc p.2.1 p.2.2 then f p.1 z else 0) =
      D.indicator (f p.1) := by
    ext z
    simp [D,Set.indicator]
  rw [he,integral_indicator (measurableSet_Icc.prod MeasurableSet.univ),
    setIntegral_prod _ (hi.integrableOn (s:=D))]
  simp

omit [FirstCountableTopology A] in
/-- Native rates plus the routed term. For an ordinary label the routed term
is the birth total. For a compensator use the negative of the charge total. -/
theorem Packet.routed (h : Packet f g) (h' : Packet q k) (M : Schedule H N S J)
    (e : Fin L ⊕ κ) (hN : 0 < N) (hc : IsCutProfile H₀)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (hY : Continuous Y) :
    Packet (fun a z => f a z + M.share e hN H₀ (Y a) z * q a z)
      (fun z => g z + k z) := by
  refine ⟨fun a => (h.meas a).add ((M.measurable_share e hN H₀ _).mul (h'.meas a)),
    ?_,h.dom.add h'.dom,?_⟩
  · intro a
    filter_upwards [h.bound a,h'.bound a] with z hz hz'
    refine (abs_add_le _ _).trans (add_le_add hz ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (M.share_le e hN hc hf (Y a) z)).trans hz'
  · intro a
    filter_upwards [h.cont a,h'.cont a] with z hz hz'
    have hu := (M.continuous_routing hN hc hf z).comp hY
    cases e with
    | inl l => exact hz.add (((continuous_apply l).comp hu.fst).continuousAt.mul hz')
    | inr i => exact hz.add (((continuous_apply i).comp hu.snd).continuousAt.mul hz')

def clipped (H : ℝ) (back : Bool) (initial : A → ℝ)
    (f : A → ℝ × ℝ → ℝ) (a : A) (t : ℝ) : ℝ :=
  max (if back then -(∫ s in Icc t H, ∫ x, f a (s,x))
    else initial a + ∫ s in Icc 0 t, ∫ x, f a (s,x)) 0

theorem Packet.clipped_path (h : Packet f g) (H : ℝ) (back : Bool)
    {initial : A → ℝ} (hi : Continuous initial) :
    ∃ U : C(A,C(↥(Icc (0:ℝ) H),ℝ)), ∀ a t, U a t = clipped H back initial f a t := by
  have hj : Continuous (fun p : A × ↥(Icc (0:ℝ) H) =>
      clipped H back initial f p.1 p.2) := by
    have ht : Continuous (fun p : A × ↥(Icc (0:ℝ) H) => (p.2:ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    cases back
    · exact ((hi.comp continuous_fst).add (h.integral.comp
        (continuous_fst.prodMk (continuous_const.prodMk ht)))).max continuous_const
    · exact (h.integral.comp
        (continuous_fst.prodMk (ht.prodMk continuous_const))).neg.max continuous_const
  exact ⟨ContinuousMap.curry ⟨_,hj⟩,fun _ _ => rfl⟩

theorem Schedule.clipped_map (M : Schedule H N S J) (e : Fin L ⊕ κ) (hN : 0 < N)
    (hc : IsCutProfile H₀) (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (hY : Continuous Y) (h : Packet f g) (h' : Packet q k)
    (back : Bool) {initial : A → ℝ} (hi : Continuous initial) :
    ∃ U : C(A,C(↥(Icc (0:ℝ) H),ℝ)), ∀ a t,
      U a t = clipped H back initial (fun b z => f b z + M.share e hN H₀ (Y b) z * q b z) a t :=
  (h.routed h' M e hN hc hf hY).clipped_path H back hi


def nativeRate (e : Fin L ⊕ κ) (Q : JointBook (Fin L) κ ν) : ℝ :=
  Sum.elim Q.gain Q.input e

def outgoingRate (e : Fin L ⊕ κ) (Q : JointBook (Fin L) κ ν) : ℝ :=
  Sum.elim (fun _ => ∑ r, ∑ i, Q.kd r i) (fun _ => issued Q) e

theorem Schedule.rate {Q : JointBook (Fin L) κ ν} (e : Fin L ⊕ κ)
    {hN : 0 < N} {Z : κ → ℝ → ℝ} {z : ℝ × ℝ}
    (h : (Q.u,Q.w) = M.routing hN H₀ Z z) :
    Q.jointRate (Sum.inl e) = nativeRate e Q + M.share e hN H₀ Z z * outgoingRate e Q := by
  rw [share,← h]
  cases e with
  | inl l =>
    rw [show (Sum.inl (Sum.inl l) : Labels (Fin L) κ ν) = la l from rfl,JointBook.left]
    simp [nativeRate,outgoingRate,JointBook.amount,Finset.sum_neg_distrib]
  | inr i => exact Q.right i

/-- Applied to the actual ad, ak and kd row averages. The two packet
assumptions concern the native and unsplit terms, not the individual
allocated rates. -/
theorem Schedule.acoustic_map (M : Schedule H N S J) (e : Fin L ⊕ κ) (hN : 0 < N)
    (hc : IsCutProfile H₀) (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (hY : Continuous Y)
    {Q : A → ℝ × ℝ → JointBook (Fin L) κ ν}
    (hw : ∀ a z, ((Q a z).u,(Q a z).w) = M.routing hN H₀ (Y a) z)
    (h : Packet (fun a z => nativeRate e (Q a z)) g)
    (h' : Packet (fun a z => outgoingRate e (Q a z)) k)
    (back : Bool) {initial : A → ℝ} (hi : Continuous initial) :
    ∃ U : C(A,C(↥(Icc (0:ℝ) H),ℝ)), ∀ a t,
      U a t = clipped H back initial (fun b z => (Q b z).jointRate (Sum.inl e)) a t := by
  have he : (fun b z => (Q b z).jointRate (Sum.inl e)) =
      (fun b z => nativeRate e (Q b z) + M.share e hN H₀ (Y b) z * outgoingRate e (Q b z)) :=
    funext fun b => funext fun z => Schedule.rate e (hw b z)
  rw [he]
  exact M.clipped_map e hN hc hf hY h h' back hi

end Clipped

/-- Fixed-point input with path primitives and the actual number of targets.
The smallness bound on L, shared derivatives, center flow, ordinary anchors
and principal derivatives are consequences of the input. -/
structure UpdateRun (γ V T : ℝ) (F : MeshRun (Fin L) κ ν N n H)
    (H₀ φ : ℝ → ℝ) (r : Fin (10*N) ≃ ν) (S : Finset κ)
    (y : ν → ℝ) (J : Finset (Fin L)) (M : Schedule H N S J) : Prop where
  motion : BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R
  plan : Shapes F.a F.d F.k y φ (meshWidth 0 N)
  ordered : Monotone (fun i => F.a.X i 0)
  rows : ∀ l, Measurable (fun z : ℝ × ℝ => (F.P z.1 z.2).rate l)
  obs : F.Observables γ
  bd : F.d.Balances (spaceRate F.P ∘ ld)
  bk : F.k.Balances (spaceRate F.P ∘ lk)
  initial : bandsMass F.a F.d F.k 0 ≤ V
  generators : MeshGenerators γ F H₀ S
  continuous : ContinuousOn (Function.uncurry F.U) (Icc 0 H ×ˢ Icc (0:ℝ) 1)
  signs : ∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0
  starts : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → meshWidth 0 N < |F.d.X i 0 - F.d.X j 0|
  path : PathUpdates γ F M
  waves : WaveMotion γ F H₀
  fine : meshWidth 0 N ≤ routeResolution H (Fintype.card S)
  mesh : 0 < N
  targets : Nonempty (↥(Jᶜ) ≃ S × Fin (10*N))
  zero : ∀ i ∉ S, F.d.m i 0 = 0
  velocity : ∀ i ∉ S, ∀ᵐ t ∂volume.restrict (Icc (M.d.time i) H),
    F.v t (ld i) = -acousticC γ (log (pressure γ (F.U t (F.d.X i t))))
      (entropy γ (F.U t (F.d.X i t)))
  weights : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x,
    ∃ Q : JointBook (Fin L) κ ν, ∃ Tad Tak Tkd,
      (F.P s x).rate = Q.jointRate ∧
      MatrixRows Q (stateMatrix γ (reference γ) 0 0) T
        (F.a.labelDensity s x) (F.d.labelDensity s x) (F.k.labelDensity s x)
        (meshColumns γ F H₀ S s) Tad Tak Tkd ∧
      (Q.u,Q.w) = M.routing mesh H₀ F.d.X (s,x) ∧
      Mask H s x Q r Tad ∧
      (InGate H s x ∨ x ∈ Ioo (0:ℝ) 1 → Targets γ F H₀ r s x Tad Tak Tkd)
  backwards : ∀ l ∈ J, ∀ t ∈ Icc 0 H,
    F.a.m l t = max (-(∫ s in t..H, spaceRate F.P (la l) s)) 0
  forwards : ∀ l ∉ J, ∀ t ∈ Icc 0 H,
    F.a.m l t = max (F.a.signedMass (spaceRate F.P ∘ la) l t) 0


theorem UpdateRun.table (u : UpdateRun γ V T F H₀ φ r S y J M)
    (hc : IsCutProfile H₀) (hH : 0 ≤ H) : TableRun γ V T F H₀ φ r S y J M := by
  obtain ⟨e⟩ := u.targets
  have hw := mesh_width_pos 0 u.mesh
  have hf := u.path.flow hH hw u.obs u.motion
  have hspeed := M.shared e hH u.mesh u.fine hc u.ordered u.waves hf
  have hs := M.bounds e hH u.mesh u.fine
  exact ⟨u.motion,u.plan,hspeed,u.rows,u.obs,u.bd,u.bk,u.initial,u.generators,hf,
    u.continuous,u.signs,u.starts,hs.1,u.path.principal_motion hf,u.waves,
    u.fine.trans (min_le_left _ _),u.mesh,u.path.anchored hw,u.zero,u.velocity,u.weights,
    u.backwards,u.forwards⟩

theorem estimates_of_updates {C : ℝ} (hT : 0 < T)
    (hg : 1 < γ) (hh : 0 < H) (hc : IsCutProfile H₀)
    (hC : 0 < C) :
    ∃ δ A M K a : ℝ, 0 < δ ∧ 0 < A ∧ 0 < M ∧ 0 < K ∧ 0 < a ∧
      ∀ V ∈ Ioc (0:ℝ) δ, ∃ D : Test → ℝ,
      ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {N k n d : ℕ}
        {F : MeshRun (Fin d) κ ν k n H} {r : Fin (10*k) ≃ ν}
        {S : Finset κ} {y : ν → ℝ} {J : Finset (Fin d)} {B : Schedule H k S J}
        {φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {W : Fin (10*k) → ℝ}
        {b σ h c G : ℝ},
      σ*b^3 ≤ 1 → UpdateRun γ V T F H₀ φ r S y J B →
      AssignedGrid γ F H₀ φ r y N z P W b σ C K a h c G →
      (∀ t ∈ Icc 0 H, Near 1 (reference γ) (A*V) (F.U t)) ∧
      EntropyBudget γ 1 H (reference γ) (A*V^3) F.U ∧
      TrialEstimate γ H (M*V) (reverseError (meshWidth 0 k) N 0) D F.U := by
  obtain ⟨δ,A,M,K,a,hδ,hA,hM,hK,ha,hr⟩ := estimates_of_table hT hg hh hc hC
  refine ⟨δ,A,M,K,a,hδ,hA,hM,hK,ha,?_⟩
  intro V hV
  obtain ⟨D,hD⟩ := hr V hV
  refine ⟨D,?_⟩
  intro κ ν _ _ N k n d F r S y J B φ z P W b σ h c G hscale u e
  exact hD hscale (u.table hc hh.le) e

end Glass.Reverse12.Weighted
