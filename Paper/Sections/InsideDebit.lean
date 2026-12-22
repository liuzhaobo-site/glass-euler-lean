import Paper.Sections.InsideBirth
import Paper.Sections.InsideCharge
import Paper.Sections.MeshAssignments

/-! §9.1. Each compensator at entry is covered by subsequent charges.
For a charge whose payer has entered, the same stationary label has only
received AD sources from groups already inside. -/
open MeasureTheory Set Real Filter
open scoped Classical
namespace Glass

variable {H w h B C V : ℝ} {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {a : TrialBand (Fin L) .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook (Fin L) κ ν}
    {c : ν → ℝ} {J : Finset (Fin L)} {O : Finset κ} {H₀ φ : ℝ → ℝ}

theorem MeshPlan.inside_debit (S : Finset κ) [Nonempty (↥S)] (j : ℕ)
    (hm : MeshPlan a d k P c J O φ w)
    (ht : BookTrial a d k P h B) (hs : TrialBand.BandBounds a d k V)
    (hk : StationaryFactors k P C V) (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B)
    (hc : IsCutProfile H₀) (hg : SharedSpeed a H₀ w) (hw : MeasurableRows P)
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i)
    (hf : ∀ l ∈ J, a.m l 0 = compUpdate P H l) :
    let p := groupWeight H₀ w (fun i => a.X i 0)
    let inside := waveInside (fun i : S => d.X i) H j a.X
    (∑ l ∈ J, entryLeaf a H₀ w inside l) ≤
      4*(2*B/h)*V*exp (C*V) * ∑ r, insideBirth P p inside H r := by
  intro p inside
  have he : EntrySystem H p inside :=
    wave_entry_system (K := fun i : S => d.A i) hH hc hm.small.1
      (fun i => d.lip i) (fun i => (hm.right i).1) a.lip (fun l => (hm.left l).1)
  let R := fun r => exp (C*V) * insideBirth P p inside H r
  have hR (r) : 0 ≤ R r := mul_nonneg (exp_pos _).le (insideBirth_nonneg hy r)
  have hpay : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ r i, (P t x).kd r i ≠ 0 →
      Entered p inside ((P t x).payer r) t → k.m r t ≤ R r := by
    filter_upwards [hm.good ht,ae_restrict_mem measurableSet_Icc] with t hr hmem
    filter_upwards [hr] with x hx
    intro r i hkd hin
    exact hm.mass_inside_bound (S := S) (j := j) ht hk hc hg hx hmem hkd hin
      (ht.insideSource_integrable hw he hh hB hy r) hy
  refine (ht.entry_charge_total hs hh hB he hf hR hpay).trans_eq ?_
  unfold R
  rw [← Finset.mul_sum, ← mul_assoc]

/-- Apply the bound to the mass and position coordinates of the same
fixed point. The coefficients of the trial estimates are kept explicit. -/
theorem inside_debit {γ b c₀ : ℝ} {α : Type} [Fintype α] {n : ℕ}
    {F : TrialRun (Fin L) κ ν α n H} {z : Slot J n α}
    (S : Finset κ) [Nonempty (↥S)] (j : ℕ)
    (hv : F.Valid γ (reference γ) c₀ b)
    (hm : MeshAssignments F.a F.d F.k F.P c J O φ w F.τ F.y)
    (hi : F.Initial J z) (hz : F.update J c₀ b = z)
    (ht : BookTrial F.a F.d F.k F.P h B) (hs : TrialBand.BandBounds F.a F.d F.k V)
    (hk : StationaryFactors F.k F.P C V) (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B)
    (hc : IsCutProfile H₀) (hg : SharedSpeed F.a H₀ w)
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (F.P t x).yad l i) :
    let p := groupWeight H₀ w (fun i => F.a.X i 0)
    let inside := waveInside (fun i : S => F.d.X i) H j F.a.X
    (∑ l ∈ J, entryLeaf F.a H₀ w inside l) ≤
      4*(2*B/h)*V*exp (C*V) * ∑ r, insideBirth F.P p inside H r := by
  obtain ⟨hx,hf,_⟩ := F.fixed z hi hz
  exact (hm.plan hx).inside_debit S j ht hs hk hH hh hB hc hg hv.rows hy hf

end Glass
