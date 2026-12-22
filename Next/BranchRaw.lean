import Next.BranchMass

/-! §§7–8. Initial, integrated and continuous quantities read from the branch ODE. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {N n : ℕ} {H₀ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

variable {F : Branch c b σ → FieldRun H N n}

theorem Solves.raw_varies (h : Solves γ H₀ hw A u) (hH : 0 ≤ H) (hb : 0 ≤ b)
    (hs : ∀ p, ReadsState (F p) (u p))
    (hr : ∀ p, ReadsRate (F p) (actualRate hw.1 (sampled H₀ hw A) p (u p)))
    (hm : ∀ p, BookMotion (F p).a (F p).d (F p).k γ (reference γ) (F p).U (F p).A
      (F p).v (F p).m (F p).R)
    (hrows : ∀ p, MeasurableRows (F p).P)
    (he : ∀ p, BookEquations (F p).a (F p).d (F p).k (F p).P γ (F p).U (F p).v (F p).R)
    (hp : ∀ p, PrincipalMotion γ (F p) (principalSet H N n))
    (hv : ∀ p l, AcousticBand H (-1) ((F p).a.X l))
    (hc : ContinuousOn (fun q : Branch c b σ × ℝ × ℝ => (F q.1).U q.2.1 q.2.2)
      (univ ×ˢ Icc 0 H ×ˢ Icc 0 1)) :
    (∀ p, Raw γ (TrialLabels.embed H N n) σ (F p) p) ∧
      Varies σ (TrialLabels.embed H N n) F := by
  obtain ⟨hbal,hmass,hfin⟩ := h.balances hH hb hs hr
  have h₀ := left_mem_Icc.mpr hH
  constructor
  · intro p
    refine ⟨?_,?_,?_,?_,?_,?_,hm p,hrows p,(hbal p).1,(hbal p).2.1,(hbal p).2.2,
      he p,hp p,hv p⟩
    · intro l
      rw [(hs p).xa l 0 h₀,h.initial]
      rfl
    · intro l
      rw [(hs p).ma l 0 h₀,max_eq_left (h.positive hb p _),h.initial]
      rfl
    · intro i
      rw [(hs p).xd _ 0 h₀,h.initial]
      rfl
    · intro i
      rw [(hs p).md _ 0 h₀,max_eq_left (h.positive hb p _),h.initial]
      rfl
    · intro i hi
      rw [(hs p).md _ 0 h₀,max_eq_left (h.positive hb p _),h.initial]
      exact (rightStart_ordinary (b:=b) hi).2
    · intro i
      rw [(hs p).stationary i 0 h₀,max_eq_left (h.positive hb p _),h.initial]
      rfl
  · refine ⟨?_,hmass,?_,fun i _ => hfin i,hc⟩
    · intro i
      exact ((aCenterCLM i).continuous.comp_continuousOn h.cont).congr
        fun p hp' => (hs p.1).xa i p.2 hp'.2
    · intro a
      let i := TrialLabels.embed H N n a
      exact ((dCenterCLM i).continuous.comp_continuousOn h.cont).congr
        fun p hp' => (hs p.1).xd i p.2 hp'.2

end Glass.LeafTable
