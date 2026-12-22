import Paper.Sections.LaunchTableRows

/-! §§8.1–3. A positive mass starting at zero requires a nonzero
birth at an earlier time. The drop of the endpoint is justified by
absolute continuity of the integral, even at a batch boundary. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Classical
namespace Glass.LaunchTable

variable {H C K V γ : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {S : Finset κ} {H₀ : ℝ → ℝ} {F : MeshRun (Fin L) κ ν N n H} (T : LaunchTable H N S)

def TimedRows (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (F : MeshRun (Fin L) κ ν N n H) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
    ∃ (j : LaunchBatch H N) (u : Fin (10*N)) (Y : Fin (Fintype.card S) → ℝ),
      t ∈ Ico (launchTime j) (launchTime j + meshWidth 0 N) ∧
      (F.P t x).w = T.weights H₀ hw j u Y

theorem prelaunch_zero (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hs : TotalStrength F.a F.d F.k F.P C K V) (hz : ∀ i ∉ S, F.d.m i 0 = 0)
    (hr : T.TimedRows H₀ hw F) :
    ∀ i ∉ S, ∀ t ∈ Icc 0 H, t ≤ T.time i → F.d.m i t = 0 := by
  intro i hi t ht htime
  apply le_antisymm _ (F.d.pos _ _ ht)
  by_contra! hp
  have hgood : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x,
      (F.P s x).birth i ≠ 0 → T.time i < t ∨ t < s := by
    filter_upwards [hr,ae_restrict_of_ae (volume.ae_ne t)] with s hrow hne
    filter_upwards [hrow] with x hx
    intro hb
    obtain ⟨j,u,Y,hj,he⟩ := hx
    have hm : i ∈ range (T.candidates hw j u) := by
      by_contra h
      exact hb ((F.P s x).birth_zero i (by rw [he,T.weights_zero hw j u Y i h]))
    obtain ⟨k,rfl⟩ := hm
    rw [(T.candidate_spec hw j u k).2.1]
    exact (lt_or_gt_of_ne hne).imp_left hj.1.trans_lt
  obtain ⟨s,hs',x,hx,hb⟩ := hs.birth_witness hgood i ht (hz i hi) hp
  exact (hx hb).elim htime.not_gt hs'.2.not_gt

theorem silent (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hs : TotalStrength F.a F.d F.k F.P C K V) (hz : ∀ i ∉ S, F.d.m i 0 = 0)
    (hr : T.TimedRows H₀ hw F) :
    ∀ i ∉ S, ∀ t ∈ Icc 0 H, t < T.time i → F.d.m i t = 0 :=
  fun i hi t ht htime => T.prelaunch_zero hw hs hz hr i hi t ht htime.le

theorem silent_valid (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ≤ (1:ℝ),
      ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {H₀ : ℝ → ℝ} {S : Finset κ}
      {T : LaunchTable H N S} {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)},
      F.Valid γ (reference γ) c b → (∀ i ∉ S, F.d.m i 0 = 0) →
      T.TimedRows H₀ hw F → ∀ i ∉ S, ∀ t ∈ Icc 0 H, t ≤ T.time i → F.d.m i t = 0 := by
  obtain ⟨η,_,hη,_,hu⟩ := trial_conclusion hg (show reference γ 1 = 0 from rfl) hH
  refine ⟨min 1 (η/11),by positivity,?_⟩
  intro b hb c hc κ ν _ _ L N n F H₀ S T hw hv hz hr
  obtain ⟨hb₁,hbη⟩ := le_min_iff.mp hb.2
  have hd := (MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk).1
  have h₀ := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hc).2
  norm_num at h₀
  obtain ⟨_,hs,_⟩ := hu (11*b) ⟨mul_nonneg (by norm_num) hb.1.le,
    by linarith only [hbη]⟩ hv.motion hd hv.eq h₀
  exact T.prelaunch_zero hw hs hz hr

end Glass.LaunchTable
