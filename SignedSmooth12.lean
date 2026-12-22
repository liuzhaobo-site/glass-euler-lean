import SignedWave12
open Real Set
open scoped ContDiff
noncomputable section
namespace Glass.Interaction12

private theorem signedPsi_C3 {γ : ℝ} (hg : 1 < γ) : ContDiff ℝ 3 (signedPsi γ) := by
  have hc : ContDiff ℝ 3 (chi γ) := by
    have h : ContDiff ℝ 3 (fun x : ℝ => alpha γ+(1-alpha γ)*exp x) := by fun_prop
    refine h.sqrt (fun x => ?_)
    rw [← chi_sq hg]; exact (pow_pos (chi_pos hg x) _).ne'
  exact (contDiff_exp.sub contDiff_const).div hc (fun x => (chi_pos hg x).ne')

theorem signedWave_C3 {γ : ℝ} (hg : 1 < γ) (i : Fin 3) :
    ContDiff ℝ 3 (fun z : ℝ × (ℝ × ℝ × ℝ) => signedWave γ i z.1 z.2) := by
  have hs : ContDiff ℝ 3 (fun z : ℝ × (ℝ × ℝ × ℝ) => z.1) := contDiff_fst
  have hq : ContDiff ℝ 3 (fun z : ℝ × (ℝ × ℝ × ℝ) => z.2.1) := by fun_prop
  have hv : ContDiff ℝ 3 (fun z : ℝ × (ℝ × ℝ × ℝ) => z.2.2.1) := by fun_prop
  have hS : ContDiff ℝ 3 (fun z : ℝ × (ℝ × ℝ × ℝ) => z.2.2.2) := by fun_prop
  have hj₀ : ContDiff ℝ 3 (jump γ) := by
    have he : jump γ = fun z => (γ+1)*z+2*γ*(log (chi γ (-z))-log (chi γ z)) := by
      funext z; rw [jump,log_div (chi_pos hg _).ne' (chi_pos hg _).ne']
    rw [he]
    have hc : ContDiff ℝ 3 (fun z => log (chi γ z)) := (logChi_smooth hg).of_le (by decide)
    exact (contDiff_const.mul contDiff_id).add (contDiff_const.mul ((hc.comp contDiff_id.neg).sub hc))
  have hj := hj₀.comp hs.neg
  have hw := (signedPsi_C3 hg).comp hs.neg
  have hR : ContDiff ℝ 3 (fun z : ℝ × ℝ => exp z.1/acousticC γ z.1 z.2) := by
    simp only [pressure_div_c hg,gasH]; fun_prop
  fin_cases i
  · exact (hq.sub hs).prodMk ((hv.sub ((hR.comp (hq.prodMk hS)).mul hw)).prodMk (hS.add hj))
  · exact hq.prodMk (hv.prodMk (hS.add hs))
  · exact (hq.add hs).prodMk ((hv.sub ((hR.comp ((hq.add hs).prodMk (hS.sub hj))).mul hw)).prodMk (hS.sub hj))

theorem signedFan_C3 {γ : ℝ} (hg : 1 < γ) : ContDiff ℝ 3 (Function.uncurry (signedFan γ)) := by
  let E := ℝ × ℝ × ℝ
  have hp : ContDiff ℝ 3 (fun z : E × E => z.1) := contDiff_fst
  have ha : ContDiff ℝ 3 (fun z : E × E => z.2) := contDiff_snd
  have h₀ := (signedWave_C3 hg 0).comp (ha.fst.prodMk hp)
  have h₁ := (signedWave_C3 hg 1).comp (ha.snd.fst.prodMk h₀)
  exact (signedWave_C3 hg 2).comp (ha.snd.snd.prodMk h₁)
end Glass.Interaction12
