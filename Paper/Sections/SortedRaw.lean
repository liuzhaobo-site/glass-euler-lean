import Paper.Sections.SortedStep
import Paper.Sections.PrincipalDrift
import Paper.Sections.LeafTimes

/-! §8.4. Raw velocities and balances with arbitrary original leaf
identities. Neither future hits nor the new generation weights are inputs. -/
noncomputable section
open Set Real MeasureTheory
open scoped Classical Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology

variable {H γ c b : ℝ} {N n : ℕ} {κ : Type} [Fintype κ]

structure Raw (γ : ℝ) (e : DyadicLabel N n ↪ κ) (σ : Order H N n)
    (F : Run H N n κ) (x : Branch c b σ) : Prop where
  pos : ∀ l, F.a.X l 0 = x.val.2.val.1.1 (σ l)
  left : ∀ l, F.a.m l 0 = mass H N n x.val.2.val (σ l)
  right : ∀ a, F.d.X (e a) 0 = DyadicLabel.start H a
  dmass : ∀ a, F.d.m (e a) 0 = DyadicLabel.mass b a
  ordinary : ∀ i ∉ DyadicLabel.principals e, F.d.m i 0 = 0
  stationary : ∀ r, F.k.m r 0 = 0
  motion : BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R
  rows : MeasurableRows F.P
  ba : F.a.Balances (spaceRate F.P ∘ la)
  bd : F.d.Balances (spaceRate F.P ∘ ld)
  bk : F.k.Balances (spaceRate F.P ∘ lk)
  eq : BookEquations F.a F.d F.k F.P γ F.U F.v F.R
  principal : PrincipalMotion γ F (DyadicLabel.principals e)
  vel : ∀ l, AcousticBand H (-1) (F.a.X l)

variable {σ : Order H N n} {F : Run H N n κ} {x : Branch c b σ} {e : DyadicLabel N n ↪ κ}

def complete (σ : Order H N n) (F : Run H N n κ)
    (τ : Fin (count H N n) → ℝ) (W : Fin (n+1) → Fin (10*N) → ℝ) : Run H N n κ :=
  { F with τ := τ ∘ σ, y := site H N n ∘ σ, W := W }

theorem Raw.sorted (h : Raw γ e σ F x) : Monotone (fun l => F.a.X l 0) := by
  simp_rw [h.pos]
  exact x.property

theorem Raw.inputs (h : Raw γ e σ F x) :
    GenerationInputs F.a F.d F.k c b (n+1) 4 :=
  DyadicLabel.inputs e h.right h.dmass h.ordinary h.stationary
    (sorted_seed σ x.val.2.val F h.pos h.left)
    ((permute_mem σ x.val.2.val).mpr x.val.2.property)

theorem Raw.valid (h : Raw γ e σ F x) (hN : 0 < N) (hw : meshWidth 0 N ≤ 1/16)
    {τ : Fin (count H N n) → ℝ} (ht : Timed e F.d.X τ)
    {W : Fin (n+1) → Fin (10*N) → ℝ} (hp : ∀ j i, 0 ≤ W j i) :
    (complete σ F τ W).Valid γ (reference γ) c b :=
  ⟨h.motion,h.rows,h.ba,h.bd,h.bk,h.eq,h.inputs,h.vel,
    fun l => ht.time (σ l),fun l => site_mem hN hw (σ l),hp⟩

theorem raw_drift (hg : 1 < γ) (hH : 512 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ : Type} [Fintype κ] {N n : ℕ} {σ : Order H N n}
      {F : Run H N n κ} {x : Branch c b σ} {e : DyadicLabel N n ↪ κ},
    Raw γ e σ F x → ∀ a, StrictAntiOn (F.d.X (e a)) (Icc 0 H) ∧
      ∀ t ∈ Icc 0 H, |F.d.X (e a) t - F.d.X (e a) 0 + t| ≤ 1 := by
  obtain ⟨δ,hδ,hd⟩ := principal_drift_of_data hg hH
  refine ⟨min (δ/11) 1,by positivity,?_⟩
  intro b hb c hc κ _ N n σ F x e h a
  obtain ⟨hδ',hb'⟩ := le_min_iff.mp hb.2
  have h₀ := (h.inputs.bounds ⟨hb.1.le,hb'⟩ hc.2).2
  norm_num at h₀
  exact hd h.motion (MeasurableRows.data _ _ _ h.rows h.ba h.bd h.bk).1 h.eq
    (h₀.trans (by linarith only [hδ'])) h.stationary h.principal
    ⟨e a,Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩

structure Varies (σ : Order H N n) (e : DyadicLabel N n ↪ κ)
    (F : Branch c b σ → Run H N n κ) : Prop where
  left : ∀ l, ContinuousOn (fun p : Branch c b σ × ℝ => (F p.1).a.X l p.2) (univ ×ˢ Icc 0 H)
  mass : ∀ l, ContinuousOn (fun p : Branch c b σ × ℝ => (F p.1).a.m l p.2) (univ ×ˢ Icc 0 H)
  right : ∀ a, ContinuousOn (fun p : Branch c b σ × ℝ => (F p.1).d.X (e a) p.2) (univ ×ˢ Icc 0 H)
  finish : ∀ l ∈ preSlots (slots H N n) σ, Continuous (fun z =>
    (F z).a.signedMass (spaceRate (F z).P ∘ la) l H)
  path : ContinuousOn (fun z : Branch c b σ × ℝ × ℝ => (F z.1).U z.2.1 z.2.2)
    (univ ×ˢ Icc 0 H ×ˢ Icc 0 1)

theorem Varies.regular (hH : 0 ≤ H) {F : Branch c b σ → Run H N n κ}
    (h : Varies σ e F) {τ : Branch c b σ → Fin (count H N n) → ℝ}
    {W : Branch c b σ → Fin (n+1) → Fin (10*N) → ℝ}
    (ht : Continuous τ) (hw : Continuous W) :
    TrialRun.Regular (fun z => complete σ (F z) (τ z) (W z)) (preSlots (slots H N n) σ) := by
  refine ⟨h.left,fun l => (continuous_apply (σ l)).comp ht,fun _ => continuous_const,
    ?_,h.finish,hw⟩
  intro l _
  exact (h.mass l).comp_continuous (continuous_id.prodMk continuous_const)
    (fun _ => ⟨mem_univ _,left_mem_Icc.mpr hH⟩)

end Glass.LeafTable

