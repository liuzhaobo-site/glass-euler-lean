import Next.LeftVelocity
import Paper.Sections.WaveAdjacentCorrection

/-! §§8.1–8.4. The truncated union agrees with the preceding envelopes
on separated trajectories. Equality of the extended speeds within a group
requires only equality of the corresponding rows of the partition. -/
noncomputable section
open Set
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H w t : ℝ} {L : ℕ} {H₀ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}

theorem prior_eq_preceding (hd : AdjacentGaps a H₀ w t) (hc : IsCutProfile H₀)
    (hw : 0 < w) (hs : SharedSpeed a H₀ w) (ht : t ∈ Icc 0 H) (l : Fin L) :
    prior w (pattern H₀ w (fun i => a.X i 0) t) (fun i => a.X i t) l =
      precedingWaves a H₀ w t l := by
  change (⋃ i, Ioc (waveLeft a H₀ w t i) (min (waveRight a H₀ w t i)
    (waveLeft a H₀ w t l))) = _
  ext x
  simp only [precedingWaves,mem_iUnion,mem_Ioc,le_min_iff]
  constructor
  · rintro ⟨i,hix,hxr,hxl⟩
    have hil := hix.trans_le hxl
    have hn : ¬0 < groupWeight H₀ w (fun k => a.X k 0) t i l :=
      fun h => hil.ne (wave_edges_eq (a := a) hc hw h).1
    have hi : i ≤ l := by
      by_contra! hli
      have hgap := hd.edge_order hc hw hs ht hli.le
        (fun h => hn ((group_equivalence hc hw _ _).symm h))
      obtain ⟨hl,hr⟩ := wave_self_bounds hc hw a t l
      linarith only [hgap,hl,hr,hil,pow_pos hw 5]
    exact ⟨i,hd.edge_order hc hw hs ht hi hn,hix,hxr⟩
  · rintro ⟨i,hgap,hix,hxr⟩
    exact ⟨i,hix,hxr,hxr.trans hgap⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν] {l i : Fin L}

theorem leftVelocity_eq_of_rows (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ)
    (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (P : CutPattern L) (t : ℝ)
    (v : SliceState L κ ν) (he : P l = P i) :
    leftVelocity γ H₀ φ w Z Y S P t v l = leftVelocity γ H₀ φ w Z Y S P t v i := by
  have hx : leftEdge w P v.1.1 l = leftEdge w P v.1.1 i :=
    congrArg (fun row : Fin L → Prop =>
      sInf (range fun j : {k // row k} => v.1.1 j - w^5)) he
  have hm : blockMass P (fun j => v.2.1 (la j)) l = blockMass P (fun j => v.2.1 (la j)) i :=
    congrArg (fun row : Fin L → Prop =>
      ∑ j, if row j then max (v.2.1 (la j)) 0 else 0) he
  unfold leftVelocity priorCost prior
  rw [hx,hm]

theorem leftVelocity_eq_of_pattern (γ : ℝ) (φ : ℝ → ℝ) (hc : IsCutProfile H₀)
    (hw : 0 < w) (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ)
    (v : SliceState L κ ν) (hp : pattern H₀ w Z t l i) :
    leftVelocity γ H₀ φ w Z Y S (pattern H₀ w Z t) t v l =
      leftVelocity γ H₀ φ w Z Y S (pattern H₀ w Z t) t v i := by
  have he : Equivalence (pattern H₀ w Z t) := group_equivalence hc hw Z t
  exact leftVelocity_eq_of_rows γ H₀ φ w Z Y S _ t v (funext fun _ =>
    propext ⟨he.trans (he.symm hp),he.trans hp⟩)

end Glass.LeafTable
