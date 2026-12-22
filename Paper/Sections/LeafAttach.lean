import Paper.Sections.LeafTimes
import Paper.Sections.DyadicInputs

/-! §8.5. Attaching the moving hit times after solving for all the
positions and balances. This step uses no ordering of the initial input. -/
noncomputable section
open Set Real
open scoped Classical
namespace Glass.LeafTable

abbrev Domain (H c b : ℝ) (N n : ℕ) := MeshInput N n (slots H N n) H c b
abbrev Run (H : ℝ) (N n : ℕ) (κ : Type) :=
  MeshRun (Fin (count H N n)) κ (Fin (10*N)) N n H

variable {H γ c b : ℝ} {N n : ℕ} {κ : Type} [Fintype κ]

def attach (F : Run H N n κ) (τ : Fin (count H N n) → ℝ) : Run H N n κ :=
  { F with τ := τ, y := site H N n }

structure Starts (e : DyadicLabel N n ↪ κ) (F : Run H N n κ) (x : Domain H c b N n) : Prop where
  pos : ∀ l, F.a.X l 0 = x.2.val.1.1 l
  left : ∀ l, F.a.m l 0 = mass H N n x.2.val l
  right : ∀ a, F.d.X (e a) 0 = DyadicLabel.start H a
  dmass : ∀ a, F.d.m (e a) 0 = DyadicLabel.mass b a
  ordinary : ∀ i ∉ DyadicLabel.principals e, F.d.m i 0 = 0
  stationary : ∀ r, F.k.m r 0 = 0

variable {F : Run H N n κ} {x : Domain H c b N n} {e : DyadicLabel N n ↪ κ}

omit [Fintype κ] in
theorem Starts.seed (hs : Starts e F x) :
    F.Seeded (slots H N n) x.2.val (tag H N n) :=
  seeded H N n F _ hs.pos hs.left

theorem Starts.inputs (hs : Starts e F x) :
    GenerationInputs F.a F.d F.k c b (n+1) 4 :=
  DyadicLabel.inputs e hs.right hs.dmass hs.ordinary hs.stationary hs.seed x.2.property

theorem attach_regular (hH : 512 ≤ H) (hN : 0 < N)
    (F : Domain H c b N n → Run H N n κ)
    (hs : ∀ z, Starts e (F z) z)
    (ha : ∀ l, ContinuousOn (fun p : Domain H c b N n × ℝ => (F p.1).a.X l p.2)
      (univ ×ˢ Icc 0 H))
    (hc : ∀ a, ContinuousOn (fun p : Domain H c b N n × ℝ => (F p.1).d.X (e a) p.2)
      (univ ×ˢ Icc 0 H))
    (hd : ∀ z a, StrictAntiOn ((F z).d.X (e a)) (Icc 0 H) ∧ ∀ t ∈ Icc 0 H,
      |(F z).d.X (e a) t - (F z).d.X (e a) 0 + t| ≤ 1)
    (hf : ∀ l ∈ slots H N n, Continuous (fun z =>
      (F z).a.signedMass (spaceRate (F z).P ∘ la) l H))
    (hw : Continuous (fun z => (F z).W)) :
    ∃ τ : Domain H c b N n → Fin (count H N n) → ℝ,
      TrialRun.Regular (fun z => attach (F z) (τ z)) (slots H N n) ∧
      ∀ z, Timed e (F z).d.X (τ z) := by
  obtain ⟨τ,hτ,ht⟩ := times hH hN e (fun z => (F z).d.X) hc (fun z => (hs z).right) hd
  refine ⟨τ,⟨ha,fun l => (continuous_apply l).comp hτ,fun _ => continuous_const,
    ?_,hf,hw⟩,ht⟩
  intro l _
  change Continuous (fun z => (F z).a.m l 0)
  simp_rw [fun z => (hs z).left l]
  exact (continuous_apply l).comp ((continuous_mass H N n).comp
    (continuous_subtype_val.comp continuous_snd))

end Glass.LeafTable

