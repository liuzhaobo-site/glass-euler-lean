import Paper.Sections.DyadicHit
import Paper.Sections.PrincipalMotion
import Paper.Sections.RunSystem

/-! §§8–9. The principal d law gives O(1) displacement error on the
whole time slab before assigning any hitting times. -/
noncomputable section
open Set Real MeasureTheory
namespace Glass

variable {γ H : ℝ}

theorem acousticC_reference (hg : 1 < γ) :
    acousticC γ (log (pressure γ (reference γ))) (entropy γ (reference γ)) = 1 := by
  have h : 0 < (triple γ 0 1) 0 := one_pos.trans hg
  rw [reference,pressure_conserved hg h,entropy_conserved hg h,acousticC_eq hg]
  change √(γ * exp (log 1) / gasTau γ (log 1) (log (1 * γ^γ))) = 1
  rw [gasTau_of_physical hg one_pos (one_pos.trans hg),exp_log one_pos,mul_one,
    div_self (one_pos.trans hg).ne',sqrt_one]

theorem principal_drift_of_data (hg : 1 < γ) (hH : 512 ≤ H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {N n : ℕ} {F : MeshRun ι κ ν N n H} {S : Finset κ},
      BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R →
      TrialData F.a F.d F.k F.P → BookEquations F.a F.d F.k F.P γ F.U F.v F.R →
      bandsMass F.a F.d F.k 0 ≤ δ → (∀ r, F.k.m r 0 = 0) →
      PrincipalMotion γ F S →
      ∀ i : S, StrictAntiOn (F.d.X i) (Icc 0 H) ∧
        ∀ t ∈ Icc 0 H, |F.d.X i t - F.d.X i 0 + t| ≤ 1 := by
  have hH' : 0 ≤ H := by linarith
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨η,_,D,hη,_,hD,hr⟩ := refined hg (show reference γ 1 = 0 from rfl) hH'
  obtain ⟨r,hr',hdy⟩ := trial_dyadic_hit (J := D) hg hp (acousticC_reference hg) hH
  let V := min η (min r 1)
  have hV : 0 < V := by unfold V; positivity
  refine ⟨V,hV,?_⟩
  intro ι κ ν _ _ _ N n F S hm hd he h₀ hz hs i
  obtain ⟨hmax,_,hk⟩ := hr V ⟨hV.le,min_le_left _ _⟩ hm hd he h₀
  have ht := left_mem_Icc.mpr hH'
  have hi : (∑ l, F.a.m l 0) ≤ 1 := by
    have ht₀ : F.a.total 0 = ∑ l, F.a.m l 0 := by simp [TrialBand.total,runningMass]
    have hv : V ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    unfold bandsMass at h₀
    linarith only [ht₀,h₀,hv,F.d.nonneg_total ht,F.k.nonneg_total ht]
  have hsys := hm.finalSystem hg hH' hmax
    ((hk hz).trans (mul_le_of_le_one_right (by positivity) hi))
  have hv : V ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hd' := hdy V ⟨hV.le,hv⟩ hsys (F.d.lip i)
  suffices h : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∃ x I B,
      HasDerivAt (F.d.X i)
        (trialVelocity γ (-1) (F.U t x) (bandsQ F.a F.d F.k t) (F.R t) I B) t by
    exact ⟨(hd' h).1,(hd' h).2.1⟩
  filter_upwards [hs i] with t hi
  refine ⟨F.d.X i t - (meshWidth 0 N)^5,{(ld i.val : Labels ι κ ν)},∅,?_⟩
  have hm' : (∫ x, bandsQ F.a F.d F.k t (ld i.val) x) = F.d.m i t := F.d.label_mass i
  rw [trialVelocity_d,Finset.sum_singleton,hm']
  exact hi

theorem principal_drift (hg : 1 < γ) (hH : 512 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
      ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
        {N n : ℕ} {F : MeshRun ι κ ν N n H} {S : Finset κ},
        F.Valid γ (reference γ) c b → PrincipalMotion γ F S →
        ∀ i : S, StrictAntiOn (F.d.X i) (Icc 0 H) ∧
          ∀ t ∈ Icc 0 H, |F.d.X i t - F.d.X i 0 + t| ≤ 1 := by
  obtain ⟨δ,hδ,hd⟩ := principal_drift_of_data hg hH
  refine ⟨min (δ/11) 1,by positivity,?_⟩
  intro b hb c hc ι κ ν _ _ _ N n F S hv hs
  obtain ⟨hδ',hb'⟩ := le_min_iff.mp hb.2
  obtain ⟨data,_⟩ := MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk
  have h₀ := (hv.init.bounds ⟨hb.1.le,hb'⟩ hc.2).2
  norm_num at h₀
  exact hd hv.motion data hv.eq (h₀.trans (by linarith only [hδ'])) hv.init.1 hs

end Glass
