import Next.BranchFlow

/-! §§7–8. Physical masses and signed balances from the state trajectory. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {N n : ℕ} {H₀ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

abbrev FieldRun (H : ℝ) (N n : ℕ) := Run H N n (TrialLabels H N n)
abbrev FieldLabel (H : ℝ) (N n : ℕ) :=
  Labels (Fin (count H N n)) (TrialLabels H N n) (Fin (10*N))

structure ReadsState (F : FieldRun H N n) (v : ℝ → EState H N n) : Prop where
  xa : ∀ i, ∀ t ∈ Icc 0 H, F.a.X i t = aCenterCLM i (v t)
  xd : ∀ i, ∀ t ∈ Icc 0 H, F.d.X i t = dCenterCLM i (v t)
  ma : ∀ i, ∀ t ∈ Icc 0 H, F.a.m i t = max (balanceCLM (la i) (v t)) 0
  md : ∀ i, ∀ t ∈ Icc 0 H, F.d.m i t = max (balanceCLM (ld i) (v t)) 0
  stationary : ∀ i, ∀ t ∈ Icc 0 H, F.k.m i t = max (balanceCLM (lk i) (v t)) 0

def ReadsRate (F : FieldRun H N n) (v : ℝ → EState H N n) : Prop :=
  ∀ l : FieldLabel H N n, ∀ᵐ t ∂volume.restrict (Icc 0 H),
    balanceCLM l (v t) = spaceRate F.P l t

theorem Solves.derivatives (h : Solves γ H₀ hw A u) (p : Branch c b σ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H),
      HasDerivAt (u p) (actualRate hw.1 (sampled H₀ hw A) p (u p) t) t :=
  (prefixSteps_iff hw.1 le_rfl).mp (onStep_prefix fun j => h.step j p)

theorem Solves.positive (h : Solves γ H₀ hw A u) (hb : 0 ≤ b)
    (p : Branch c b σ) (l : FieldLabel H N n) :
    0 ≤ balanceCLM l (u p 0) := by
  rw [h.initial]
  exact initialState_pos (γ:=γ) hb σ p l

variable {F : Branch c b σ → FieldRun H N n}

theorem Solves.balances (h : Solves γ H₀ hw A u) (hH : 0 ≤ H) (hb : 0 ≤ b)
    (hs : ∀ p, ReadsState (F p) (u p))
    (hr : ∀ p, ReadsRate (F p) (actualRate hw.1 (sampled H₀ hw A) p (u p))) :
    (∀ p, (F p).a.Balances (spaceRate (F p).P ∘ la) ∧
      (F p).d.Balances (spaceRate (F p).P ∘ ld) ∧
      (F p).k.Balances (spaceRate (F p).P ∘ lk)) ∧
    (∀ i, ContinuousOn (fun p : Branch c b σ × ℝ => (F p.1).a.m i p.2) (univ ×ˢ Icc 0 H)) ∧
    ∀ i, Continuous (fun p => (F p).a.signedMass (spaceRate (F p).P ∘ la) i H) := by
  have ha := TrialBand.balances_family (fun p => (F p).a) hH
    (fun i => balanceCLM (la i)) (R := fun p => spaceRate (F p).P ∘ la)
    h.cont (h.ac hH) h.derivatives (fun p i => hr p (la i))
    (fun p i => h.positive hb p (la i)) (fun p => (hs p).ma)
  have hd := TrialBand.balances_family (fun p => (F p).d) hH
    (fun i => balanceCLM (ld i)) (R := fun p => spaceRate (F p).P ∘ ld)
    h.cont (h.ac hH) h.derivatives (fun p i => hr p (ld i))
    (fun p i => h.positive hb p (ld i)) (fun p => (hs p).md)
  have hk := TrialBand.balances_family (fun p => (F p).k) hH
    (fun i => balanceCLM (lk i)) (R := fun p => spaceRate (F p).P ∘ lk)
    h.cont (h.ac hH) h.derivatives (fun p i => hr p (lk i))
    (fun p i => h.positive hb p (lk i)) (fun p => (hs p).stationary)
  exact ⟨fun p => ⟨ha.1 p,hd.1 p,hk.1 p⟩,ha.2.1,ha.2.2.2⟩

end Glass.LeafTable
