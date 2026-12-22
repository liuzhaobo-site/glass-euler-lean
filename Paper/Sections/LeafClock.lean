import Paper.Sections.LeafAttach
import Paper.Sections.PrincipalDrift

/-! §§8.4–9.2. Regularity of the finite update before any fixed point.
The assumptions mention only the equations for the trajectories,
the raw balances and the weights. The clock is an output. -/
noncomputable section
open Set Real MeasureTheory
open scoped Classical Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology

variable {H γ c b : ℝ} {φ : ℝ → ℝ} {N n : ℕ} {κ : Type} [Fintype κ]

structure Evolution (γ : ℝ) (e : DyadicLabel N n ↪ κ)
    (F : Run H N n κ) (x : Domain H c b N n) : Prop where
  starts : Starts e F x
  motion : BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R
  rows : MeasurableRows F.P
  ba : F.a.Balances (spaceRate F.P ∘ la)
  bd : F.d.Balances (spaceRate F.P ∘ ld)
  bk : F.k.Balances (spaceRate F.P ∘ lk)
  eq : BookEquations F.a F.d F.k F.P γ F.U F.v F.R
  principal : PrincipalMotion γ F (DyadicLabel.principals e)
  vel : ∀ l, AcousticBand H (-1) (F.a.X l)
  positive : ∀ j i, 0 ≤ F.W j i

variable {F : Run H N n κ} {e : DyadicLabel N n ↪ κ} {x : Domain H c b N n}
    {τ : Fin (count H N n) → ℝ}

theorem Evolution.valid (h : Evolution γ e F x) (hN : 0 < N)
    (hw : meshWidth 0 N ≤ 1/16) (ht : Timed e F.d.X τ) :
    (attach F τ).Valid γ (reference γ) c b :=
  ⟨h.motion,h.rows,h.ba,h.bd,h.bk,h.eq,h.starts.inputs,h.vel,ht.time,
    site_mem hN hw,h.positive⟩

theorem clock_family (hg : 1 < γ) (hH : 512 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ : Type} [Fintype κ] {N n : ℕ} {e : DyadicLabel N n ↪ κ}
      (F : Domain H c b N n → Run H N n κ),
    0 < N → meshWidth 0 N ≤ 1/16 → (∀ z, Evolution γ e (F z) z) →
    (∀ l, ContinuousOn (fun p : Domain H c b N n × ℝ => (F p.1).a.X l p.2)
      (univ ×ˢ Icc 0 H)) →
    (∀ a, ContinuousOn (fun p : Domain H c b N n × ℝ => (F p.1).d.X (e a) p.2)
      (univ ×ˢ Icc 0 H)) →
    (∀ l ∈ slots H N n, Continuous (fun z =>
      (F z).a.signedMass (spaceRate (F z).P ∘ la) l H)) →
    Continuous (fun z => (F z).W) →
    ∃ τ : Domain H c b N n → Fin (count H N n) → ℝ,
      TrialRun.Regular (fun z => attach (F z) (τ z)) (slots H N n) ∧
      ∀ z, Timed e (F z).d.X (τ z) ∧
        (attach (F z) (τ z)).Valid γ (reference γ) c b ∧
        (attach (F z) (τ z)).Seeded (slots H N n) z.2.val (tag H N n) := by
  obtain ⟨δ,hδ,hd⟩ := principal_drift_of_data hg hH
  refine ⟨min (δ/11) 1,by positivity,?_⟩
  intro b hb c hc κ _ N n e F hN hw h ha hcont hf hW
  obtain ⟨hδ',hb'⟩ := le_min_iff.mp hb.2
  have hd' (z : Domain H c b N n) (a : DyadicLabel N n) :
      StrictAntiOn ((F z).d.X (e a)) (Icc 0 H) ∧
      ∀ t ∈ Icc 0 H, |(F z).d.X (e a) t - (F z).d.X (e a) 0 + t| ≤ 1 := by
    have hz := h z
    obtain ⟨data,_⟩ := MeasurableRows.data _ _ _ hz.rows hz.ba hz.bd hz.bk
    have h₀ := (hz.starts.inputs.bounds ⟨hb.1.le,hb'⟩ hc.2).2
    norm_num at h₀
    exact hd hz.motion data hz.eq (h₀.trans (by linarith only [hδ'])) hz.starts.stationary
      hz.principal ⟨e a,Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨τ,hr,ht⟩ := attach_regular hH hN F (fun z => (h z).starts) ha hcont hd' hf hW
  exact ⟨τ,hr,fun z => ⟨ht z,(h z).valid hN hw (ht z),
    seeded H N n _ _ (h z).starts.pos (h z).starts.left⟩⟩

end Glass.LeafTable

