import Paper.Sections.Settled
import Paper.Sections.PlanStationary
import Paper.Sections.TerminalState

/-! §8.5. The entropy primitive is anchored at x = 1/2. Its variation
on the entire line is controlled by the stationary mass. -/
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

open scoped ContDiff

def ExitProfile (γ : ℝ) (f : Profile) (Q : ℝ → ℝ) (M : ℝ) : Prop :=
  ∃ q u : ℝ, ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ Antitone S ∧
    (∀ x, -deriv S x = Q x) ∧ tsupport Q ⊆ Ioo (-(1:ℝ)/4) (5/4) ∧
    eVariationOn S univ ≤ ENNReal.ofReal M ∧
    ∀ x ∈ Ioo (0:ℝ) 1, f x = gasState γ q u (S x) ∧ f x 1 = u ∧ entropy γ (f x) = S x

variable {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
    {R : ℝ → Labels ι κ ν → GasMatrix}

theorem MeshPlan.profile (hm : MeshPlan a d k P c J O φ w)
    (hg : 1 < γ) (hH : 0 ≤ H) (hs : BookMotion a d k γ p U A v m R)
    (hc : ∀ r, c r ∈ Icc (-(1:ℝ)/8) (9/8))
    (ha : ∀ x ∈ Ioo (0:ℝ) 1, ∀ l, a.labelDensity H x l = 0)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∀ i, d.labelDensity H x i = 0) :
    ExitProfile γ (U H) (bandDensity k.X k.m k.φ H) (k.total H) := by
  let Q := bandDensity k.X k.m k.φ H
  let u : ℝ := 1/2
  let S₀ := entropy γ (U H u) + ∫ t in (0:ℝ)..u, Q t
  have hpos : u ∈ Ioo (0:ℝ) 1 := by norm_num [u]
  have hval : entropy γ (U H u) = entropyPrimitive S₀ Q u := by
    simp [entropyPrimitive,S₀]
  have ht := right_mem_Icc.mpr hH
  obtain ⟨hreg,hsp⟩ := hm.stationary_regular_at ht hc
  obtain ⟨q,r,h⟩ := stationary_slice_anchor hg (fun x _ => hs.physical H ht x)
    (fun _ _ => rfl) (hs.terminal_state hH ha hd) hpos hval
    (fun x _ => entropyPrimitive_deriv S₀ hreg.continuous x)
  have hn : ∀ x, 0 ≤ Q x := fun x => Finset.sum_nonneg fun r _ => k.density_pos ht x r
  obtain ⟨he,hm',_,_,hder,hvar⟩ := entropy_primitive S₀ hreg hn
    ((subset_tsupport Q).trans hsp) (k.density_total ht).2
  refine ⟨q,r,entropyPrimitive S₀ Q,he,hm',hder,hsp,hvar,fun x hx => ⟨h x hx,?_,?_⟩⟩
  · rw [h x hx]
    rfl
  rw [h x hx,gasState_entropy hg]

end Glass
