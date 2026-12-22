import Paper.Sections.MeshProfile

/-! §8.5, pp. 13–14. The state at both endpoints. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}
variable {φ : ℝ → ℝ} {w u z s x C K D : ℝ} {c : ν → ℝ} {J : Finset ι} {O : Finset κ}


def MeshSlices (γ : ℝ) (p : State) (U : Path) (a : TrialBand ι .a H)
    (d : TrialBand κ .d H) (k : TrialBand ν .k H) : Prop :=
  (∀ x ∈ Ioo (0:ℝ) 1, stateMatrix γ (U 0 x) = stateMatrix γ p) ∧
  (Physical γ p → ∀ x ∈ Ioo (0:ℝ) 1, U 0 x = p) ∧
  (∀ x ∈ Icc (-1:ℝ) 2, (∀ l, a.labelDensity H x l = 0) ∧ ∀ i, d.labelDensity H x i = 0) ∧
  (∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun y => stateMatrix γ (U H y))
      (stateMatrix γ (U H x) * (bandDensity k.X k.m k.φ H x • gasGenerator γ 0 (-1) 0)) x) ∧
  ExitProfile γ (U H) (bandDensity k.X k.m k.φ H) (k.total H)

theorem mesh_slices (hg : 1 < γ) (hp : p 1 = 0) (hH : 512 ≤ H) :
    ∃ η : ℝ, 0 < η ∧ ∀ V ∈ Icc (0:ℝ) η,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
      {P : ℝ → ℝ → CrossingBook ι κ ν}
      {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
      {R : ℝ → Labels ι κ ν → GasMatrix},
      BookMotion a d k γ p U A v m R → MeasurableRows P →
      a.Balances (spaceRate P ∘ la) → d.Balances (spaceRate P ∘ ld) →
      k.Balances (spaceRate P ∘ lk) →
      BookEquations a d k P γ U v R → bandsMass a d k 0 ≤ V →
      ∀ {c : ν → ℝ} {J : Finset ι} {O : Finset κ} {φ : ℝ → ℝ} {w : ℝ},
      MeshPlan a d k P c J O φ w → (∀ l ∈ J, a.m l 0 = compUpdate P H l) →
      (∀ r, c r ∈ Icc (-(1:ℝ)/8) (9/8)) →
      Settled a d k P J w ∧ MeshSlices γ p U a d k ∧
      ((∃ i ∉ O, 0 < d.m i 0) →
        |sSup ((fun p : ℝ × ℝ => p.2+p.1/2) '' MeshAcoustic a d) - H/4| ≤ 107) := by
  have hH' : 0 ≤ H := by linarith
  obtain ⟨η,B,C,K,hη,hB,_,_,ht⟩ := settled hg hp hH'
  refine ⟨η,hη,?_⟩
  intro V hv ι κ ν _ _ _ a d k P U A v m R hm hw ha hd hk eq h₀ c J O φ w hp' hf hc
  obtain ⟨hu,hs,he⟩ := ht V hv hm hw ha hd hk eq h₀ hp' hf
  have hb := fun l hl => (he.2.1 l hl).2.2
  have hi := hp'.initial_clear hH hu (exp_pos _) hB.le he.1 hb
  have hlast := hp'.cleared hH hu hs hb
  have sub : Ioo (0:ℝ) 1 ⊆ Icc (-1:ℝ) 2 :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))
  have hka := fun r => (hp'.stationary r).1
  have hi₁ := fun x hx => (hi x (sub hx)).1
  have hi₂ := fun x hx => (hi x (sub hx)).2
  have he₁ := fun x hx => (hlast x (sub hx)).1
  have he₂ := fun x hx => (hlast x (sub hx)).2
  exact ⟨he,⟨hm.initial_state hH' hi₁ hi₂ hka,
    fun hph => hm.initial_physical hg hph hH' hi₁ hi₂ hka,hlast,hm.terminal_state hH' he₁ he₂,
    hp'.profile hg hH' hm hc he₁ he₂⟩,fun hn => hp'.sup hs hn (hp'.ceiling hu hs hb)⟩

end Glass
