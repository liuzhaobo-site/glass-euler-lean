import Paper.Sections.InsideDebit
import Paper.Sections.InsideGrowth
import Paper.Sections.MeshVolume

/-! §9.1. The compensator entry masses are paid by restricted births.
The coefficients below are chosen before b, c, n or the trial. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Classical
namespace Glass

private theorem debit_growth {r K V E M D : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hV : V ∈ Icc (0:ℝ) 1) (hE : 0 ≤ E) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    4*r*V*exp (D*V)*(K*(8*V^2*E+16*V^3*M)) ≤
      64*r*exp D*K*(V^3*E+M) := by
  have hv := hV.1
  have h₁ := exp_le_exp.mpr (mul_le_of_le_one_right hD hV.2)
  have h₂ : V^4 ≤ 1 := pow_le_one₀ hv hV.2
  calc
    _ ≤ 4*r*V*exp D*(K*(8*V^2*E+16*V^3*M)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)
    _ = 64*r*exp D*K*((V^3*E)/2+V^4*M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (half_le_self (by positivity))
      (mul_le_of_le_one_left hM h₂)) (by positivity)

variable {γ H : ℝ} {H₀ φ : ℝ → ℝ}

theorem inside_control (hg : 1 < γ) (hH : 0 ≤ H) (hp : IsCutProfile H₀)
    (K : ℝ) (hK : 0 < K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ}
      {S : Finset κ} [Nonempty (↥S)],
      0 < N → F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → F.update J c b = z →
      SharedSpeed F.a H₀ (meshWidth 0 N) →
      ∀ j : Fin (n+1),
      let V := bandsMass F.a F.d F.k 0
      (∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l,
      Entered (groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0))
        (waveInside (fun v : S => F.d.X v) H j.val F.a.X) l t → ∀ d,
      (F.P t x).yad l d ≤
        K * entrySquare (fun u : S => F.d.X u) F.a H₀ (meshWidth 0 N) j.val *
          (F.a.labelDensity t x l * F.d.labelDensity t x d) +
        K*V^2 *
          ((if l ∈ lateSet tag j.val then F.a.labelDensity t x l else 0) * F.d.labelDensity t x d)) →
      (∑ l ∈ J, waveLeaf F H₀ S j l) ≤
        C*(V^3 * entrySquare (fun u : S => F.d.X u) F.a H₀ (meshWidth 0 N) j.val +
          generationMass c b j.val) := by
  let h := stateMatrix γ (reference γ) 0 0
  have hh : 0 < h := exp_pos _
  obtain ⟨η,B,hη,hB,ht⟩ := trial_conclusion hg (show reference γ 1 = 0 from rfl) hH
  obtain ⟨δ,hδ,hm⟩ := entry_mass_control hg hH
  refine ⟨min δ (min (1/11) (η/11)),64*(2*B/h)*exp (8*(36*B))*K,
    by positivity,by positivity,?_⟩
  intro b hb c hc κ ν _ _ L N n J tag F W z r i y O S _ hN hv ha hi hz hs j V hu
  obtain ⟨hbδ,hb'⟩ := le_min_iff.mp hb.2
  obtain ⟨hb₁,hbη⟩ := le_min_iff.mp hb'
  have hV : 0 ≤ V := hb.1.le.trans (ha.volume hN hH)
  have hv₁ : V ≤ 11*b := by
    have h₁ := (hv.init.bounds ⟨hb.1.le,by linarith⟩ hc.2).2
    norm_num at h₁
    exact h₁
  obtain ⟨data,hw⟩ := MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk
  obtain ⟨hbook,hstrength,_,hy,_⟩ :=
    ht V ⟨hV,by linarith⟩ hv.motion data hv.eq le_rfl
  have hk := hbook.stationaryFactors hw hstrength.bands hH hh hB.le hy
  have he := wave_entry_system (j := j.val) (K := fun k : S => F.d.A k)
    (D := fun k : S => F.d.X k) hH hp ha.mesh.small.1 (fun k => F.d.lip k)
    (fun k => (ha.mesh.right k).1) F.a.lip hv.vel
  have hprod := inside_growth hH hK.le hb.1 hc.1 hi hz (hm b ⟨hb.1,hbδ⟩ c hc hv)
    hstrength.bands j (hbook.insideSource_integrable hv.rows he hh hB.le hy) hu
  have hdebit := inside_debit S j.val hv ha.mesh hi.initial hz hbook hstrength.bands hk
    hH hh hB.le hp hs hy
  have hb₀ := hb.1
  exact hdebit.trans ((mul_le_mul_of_nonneg_left hprod
    (by positivity : 0 ≤ 4*(2*B/h)*V*exp (8*(36*B)*V))).trans
    (debit_growth (by positivity) hK.le ⟨hV,by linarith⟩
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by unfold generationMass; positivity)
      (by positivity)))

end Glass
