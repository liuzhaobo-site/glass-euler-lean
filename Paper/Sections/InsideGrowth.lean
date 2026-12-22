import Paper.Sections.RestrictedBirth
import Paper.Sections.EntryReduction

/-! §9.1. Bounds for the stationary source before any debit. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace Glass

variable {γ c b H : ℝ} {H₀ φ : ℝ → ℝ} {L N n : ℕ}
    {κ ν : Type} [Fintype κ] [Fintype ν]
    {J : Finset (Fin L)} {tag : CellTag (Fin L) N n}
    {F : MeshRun (Fin L) κ ν N n H} {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
    {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
    {y : ν → ℝ} {O S : Finset κ} [Nonempty (↥S)]
variable {K V : ℝ}

theorem inside_growth (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hb : 0 < b) (hc : 0 < c) (hi : F.Seeded J z tag) (hz : F.update J c b = z)
    (hm : ∀ l s t, s ∈ Icc 0 H → t ∈ Icc 0 H → s ≤ t → F.a.m l t ≤ 2*F.a.m l s)
    (hs : TrialBand.BandBounds F.a F.d F.k V) (j : Fin (n+1))
    (ha : ∀ r, Integrable (fun z : ℝ × ℝ => insideSource F.P
      (groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0))
      (waveInside (fun v : S => F.d.X v) H j.val F.a.X) r z.1 z.2)
        ((volume.restrict (Icc 0 H)).prod volume))
    (hu : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l,
      Entered (groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0))
        (waveInside (fun v : S => F.d.X v) H j.val F.a.X) l t → ∀ d,
      (F.P t x).yad l d ≤
        K * entrySquare (fun u : S => F.d.X u) F.a H₀ (meshWidth 0 N) j.val *
          (F.a.labelDensity t x l * F.d.labelDensity t x d) +
        K*V^2 *
          ((if l ∈ lateSet tag j.val then F.a.labelDensity t x l else 0) * F.d.labelDensity t x d)) :
    (∑ r, insideBirth F.P (groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0))
      (waveInside (fun v : S => F.d.X v) H j.val F.a.X) H r) ≤
      K * (8*V^2 * entrySquare (fun u : S => F.d.X u) F.a H₀ (meshWidth 0 N) j.val +
          16*V^3 * generationMass c b j.val) := by
  let E := entrySquare (fun u : S => F.d.X u) F.a H₀ (meshWidth 0 N) j.val
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : 0 ≤ K*E := by positivity
  have hD : 0 ≤ K*V^2 := by positivity
  apply (restricted_birth (a := F.a) (d := F.d) hA hD (lateSet tag j.val) ha hu).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left hs.ad hA)
    (mul_le_mul_of_nonneg_left (hi.late_cross hz hH hb hc hm hs.td j.val) hD)).trans_eq
      (by unfold E; ring)

end Glass
