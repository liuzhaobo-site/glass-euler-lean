import Paper.Sections.TrialRun

/-! §§8.4–9.1. The continuity required here concerns trajectories
and data only. The update invariance follows from the equation estimates. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {ι κ ν α X : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α]
    {J : Finset ι} {n : ℕ} {c b : ℝ}

namespace TrialRun
variable [TopologicalSpace X] (F : X → TrialRun ι κ ν α n H)

structure Regular (J : Finset ι) : Prop where
  paths : ∀ l, ContinuousOn (fun z : X × ℝ => (F z.1).a.X l z.2) (univ ×ˢ Icc 0 H)
  hits : ∀ l, Continuous (fun x => (F x).τ l)
  points : ∀ l, Continuous (fun x => (F x).y l)
  start : ∀ l ∈ J, Continuous (fun x => (F x).a.m l 0)
  finish : ∀ l ∈ J, Continuous (fun x =>
    (F x).a.signedMass (spaceRate (F x).P ∘ la) l H)
  weights : Continuous (fun x => (F x).W)

theorem continuous_update (hH : 0 ≤ H) (hc : 0 < c) (hb : 0 < b)
    (hr : Regular F J) (hv : ∀ x, (F x).Valid γ p c b)
    (ht : ∀ x, BookTrial (F x).a (F x).d (F x).k (F x).P h B) :
    Continuous (fun x => (F x).update J c b) := by
  have hh := jointHit_continuousOn (A := fun x => (F x).a)
    (D := fun x => (F x).d) (K := fun x => (F x).k) (Q := fun x => (F x).P)
    (T := fun x => (F x).τ) (Y := fun x => (F x).y) J hH (fun x _ => ht x)
    hr.paths (fun l => (hr.hits l).continuousOn) (fun l => (hr.points l).continuousOn)
    (fun l x _ => (hv x).time l) (fun l hl => (hr.start l hl).continuousOn)
    (fun l hl => (hr.finish l hl).continuousOn)
  exact (continuousOn_univ.mp hh).prodMk ((targetUpdate_continuous hc hb).comp hr.weights)

end TrialRun

theorem trial_update (hg : 1 < γ) (hp : p 1 = 0) (hH : 2 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {ι κ ν α X : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α]
      [TopologicalSpace X] {n : ℕ} {J : Finset ι} {F : X → TrialRun ι κ ν α n H},
      TrialRun.Regular F J → (∀ x, (F x).Valid γ p c b) →
      Continuous (fun x => (F x).update J c b) ∧
      ∀ x, (F x).update J c b ∈ slotDomain J n α H c b := by
  have hH' : 0 ≤ H := by linarith
  obtain ⟨ε,E,F,hε,_,_,hbudget⟩ := generation_budget hg hp hH'
  obtain ⟨η,B,hη,_,ht⟩ := trial_conclusion hg hp hH'
  refine ⟨min ε (min 1 (η/11)), by positivity,?_⟩
  intro b hb c hc ι κ ν α X _ _ _ _ _ n J G hr hv
  obtain ⟨hε',hle⟩ := le_min_iff.mp hb.2
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hle
  constructor
  · apply TrialRun.continuous_update G (h := stateMatrix γ p 0 0) (B := B)
      hH' hc.1 hb.1 hr hv
    intro x
    have hv' := hv x
    obtain ⟨hd,_⟩ := MeasurableRows.data _ _ _ hv'.rows hv'.ba hv'.bd hv'.bk
    have h₀ := (hv'.init.bounds ⟨hb.1.le,h₁⟩ hc.2).2
    norm_num at h₀
    exact (ht (11*b) ⟨by linarith [hb.1],by linarith⟩ hv'.motion hd hv'.eq h₀).1
  intro x
  have h := hv x
  obtain ⟨_,_,hs,hsmall⟩ := hbudget b ⟨hb.1.le,hε'⟩ c hc.2 n
    h.motion h.rows h.ba h.bd h.bk h.eq h.init
  exact ⟨jointHit_range _ _ J hH h.vel h.time h.cell ((hs J).trans hsmall),
    targetUpdate_mem hc.1 hb.1 h.positive⟩

end Glass
