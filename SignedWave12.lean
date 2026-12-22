import Next.FanInverse
import Next.PredictFan
import Next.JumpPositive
import Paper.Sections.Exponent
open Real Set
open scoped ContDiff
noncomputable section
namespace Glass.Interaction12

def signedPsi (γ x : ℝ) := (exp x-1)/chi γ x

def signedWave (γ : ℝ) (i : Fin 3) (σ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if i=0 then (p.1-σ,p.2.1-exp p.1/acousticC γ p.1 p.2.2*signedPsi γ (-σ),p.2.2+jump γ (-σ))
  else if i=1 then (p.1,p.2.1,p.2.2+σ)
  else let q := p.1+σ
       let S := p.2.2-jump γ (-σ)
       (q,p.2.1-exp q/acousticC γ q S*signedPsi γ (-σ),S)

def signedFan (γ : ℝ) (p a : ℝ × ℝ × ℝ) :=
  signedWave γ 2 a.2.2 (signedWave γ 1 a.2.1 (signedWave γ 0 a.1 p))

theorem signedWave_zero (γ : ℝ) (i : Fin 3) (p : ℝ × ℝ × ℝ) : signedWave γ i 0 p = p := by
  simp [signedWave,signedPsi]

theorem signedWave_compression {γ σ : ℝ} (hσ : σ ≤ 0) (i : Fin 3) (p : ℝ × ℝ × ℝ) :
    signedWave γ i σ p = spaceWave γ i σ p := by
  simp [signedWave,spaceWave,wavePsi,signedPsi,neg_nonneg.mpr hσ]

theorem signedFan_slot (γ : ℝ) (i : Fin 3) (σ : ℝ) (p : ℝ × ℝ × ℝ) :
    signedFan γ p (waveSlot i σ) = signedWave γ i σ p := by
  fin_cases i <;> simp [signedFan,waveSlot,signedWave_zero]

private theorem signedPsi_reg {γ : ℝ} (hg : 1 < γ) : ContDiff ℝ 2 (signedPsi γ) := by
  have hc : ContDiff ℝ 2 (chi γ) := by
    have h : ContDiff ℝ 2 (fun x : ℝ => alpha γ+(1-alpha γ)*exp x) := by fun_prop
    refine h.sqrt (fun x => ?_)
    rw [← chi_sq hg]; exact (pow_pos (chi_pos hg x) _).ne'
  exact (contDiff_exp.sub contDiff_const).div hc (fun x => (chi_pos hg x).ne')

theorem signedWave_reg {γ : ℝ} (hg : 1 < γ) (i : Fin 3) :
    ContDiff ℝ 2 (fun z : ℝ × (ℝ × ℝ × ℝ) => signedWave γ i z.1 z.2) := by
  have hs : ContDiff ℝ 2 (fun z : ℝ × (ℝ × ℝ × ℝ) => z.1) := contDiff_fst
  have hq : ContDiff ℝ 2 (fun z : ℝ × (ℝ × ℝ × ℝ) => z.2.1) := by fun_prop
  have hv : ContDiff ℝ 2 (fun z : ℝ × (ℝ × ℝ × ℝ) => z.2.2.1) := by fun_prop
  have hS : ContDiff ℝ 2 (fun z : ℝ × (ℝ × ℝ × ℝ) => z.2.2.2) := by fun_prop
  have hj₀ : ContDiff ℝ 2 (jump γ) := by
    have he : jump γ = fun z => (γ+1)*z+2*γ*(log (chi γ (-z))-log (chi γ z)) := by
      funext z; rw [jump,log_div (chi_pos hg _).ne' (chi_pos hg _).ne']
    rw [he]
    have hc : ContDiff ℝ 2 (fun z => log (chi γ z)) := (logChi_smooth hg).of_le (by decide)
    exact (contDiff_const.mul contDiff_id).add (contDiff_const.mul ((hc.comp contDiff_id.neg).sub hc))
  have hj := hj₀.comp hs.neg
  have hw := (signedPsi_reg hg).comp hs.neg
  have hR : ContDiff ℝ 2 (fun z : ℝ × ℝ => exp z.1/acousticC γ z.1 z.2) := by
    simp only [pressure_div_c hg,gasH]; fun_prop
  fin_cases i
  · exact (hq.sub hs).prodMk ((hv.sub ((hR.comp (hq.prodMk hS)).mul hw)).prodMk (hS.add hj))
  · exact hq.prodMk (hv.prodMk (hS.add hs))
  · exact (hq.add hs).prodMk ((hv.sub ((hR.comp ((hq.add hs).prodMk (hS.sub hj))).mul hw)).prodMk (hS.sub hj))

theorem signedFan_reg {γ : ℝ} (hg : 1 < γ) : ContDiff ℝ 2 (Function.uncurry (signedFan γ)) := by
  let E := ℝ × ℝ × ℝ
  have hp : ContDiff ℝ 2 (fun z : E × E => z.1) := contDiff_fst
  have ha : ContDiff ℝ 2 (fun z : E × E => z.2) := contDiff_snd
  have h₀ := (signedWave_reg hg 0).comp (ha.fst.prodMk hp)
  have h₁ := (signedWave_reg hg 1).comp (ha.snd.fst.prodMk h₀)
  exact (signedWave_reg hg 2).comp (ha.snd.snd.prodMk h₁)
end Glass.Interaction12
