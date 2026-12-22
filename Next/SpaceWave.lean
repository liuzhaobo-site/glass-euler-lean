import Next.RiemannStates
import Next.JumpPositive
import Mathlib.Tactic.FinCases

open Real
noncomputable section
namespace Glass

/-- Spatial wave maps from left to right in (log pressure, velocity, entropy).
Both acoustic families have temporal log-pressure step -σ. In family 2
the incident state lies to the right, so its pressure and entropy must
be recovered before computing the velocity increment. -/
def spaceWave (γ : ℝ) (i : Fin 3) (σ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if i = 0 then
    (p.1-σ, p.2.1 - exp p.1 / acousticC γ p.1 p.2.2 * wavePsi γ (-σ),
      p.2.2 + jump γ (max (-σ) 0))
  else if i = 1 then (p.1, p.2.1, p.2.2+σ)
  else
    let q := p.1+σ
    let S := p.2.2 - jump γ (max (-σ) 0)
    (q, p.2.1 - exp q / acousticC γ q S * wavePsi γ (-σ), S)

variable {γ : ℝ}

theorem spaceWave_zero (hg : 1 < γ) (i : Fin 3) (p : ℝ × ℝ × ℝ) :
    spaceWave γ i 0 p = p := by
  simp [spaceWave,wavePsi_zero hg]

theorem spaceWave_smooth (hg : 1 < γ) (i : Fin 3) :
    ContDiff ℝ 2 (fun z : ℝ × (ℝ × ℝ × ℝ) => spaceWave γ i z.1 z.2) := by
  have hs : ContDiff ℝ 2 (fun z : ℝ × (ℝ × ℝ × ℝ) => z.1) := contDiff_fst
  have hq : ContDiff ℝ 2 (fun z : ℝ × (ℝ × ℝ × ℝ) => z.2.1) := by fun_prop
  have hv : ContDiff ℝ 2 (fun z : ℝ × (ℝ × ℝ × ℝ) => z.2.2.1) := by fun_prop
  have hS : ContDiff ℝ 2 (fun z : ℝ × (ℝ × ℝ × ℝ) => z.2.2.2) := by fun_prop
  have hj := (jump_positive_smooth hg).comp hs.neg
  have hw := (wavePsi_smooth hg).comp hs.neg
  have hR : ContDiff ℝ 2 (fun z : ℝ × ℝ => exp z.1 / acousticC γ z.1 z.2) := by
    simp only [pressure_div_c hg,gasH]
    fun_prop
  fin_cases i
  · exact (hq.sub hs).prodMk ((hv.sub ((hR.comp (hq.prodMk hS)).mul hw)).prodMk (hS.add hj))
  · exact hq.prodMk (hv.prodMk (hS.add hs))
  · exact (hq.add hs).prodMk ((hv.sub ((hR.comp
      ((hq.add hs).prodMk (hS.sub hj))).mul hw)).prodMk (hS.sub hj))

private theorem spaceWave_inj (hg : 1 < γ) (p r : ℝ × ℝ × ℝ)
    (h : gasState γ p.1 p.2.1 p.2.2 = gasState γ r.1 r.2.1 r.2.2) : p = r := by
  obtain ⟨hq,hv⟩ := (contact_iff hg _ _ _ _ _ _).mp (congrArg (flux γ) h)
  have hS := congrArg (entropy γ) h
  rw [gasState_entropy hg,gasState_entropy hg] at hS
  exact Prod.ext hq (Prod.ext hv hS)

theorem spaceWave_left_iff (hg : 1 < γ) (σ : ℝ) (p r : ℝ × ℝ × ℝ) :
    spaceWave γ 0 σ p = r ↔
      waveState γ (-1) p.1 p.2.1 p.2.2 (-σ) = gasState γ r.1 r.2.1 r.2.2 := by
  have he : waveState γ (-1) p.1 p.2.1 p.2.2 (-σ) =
      gasState γ (spaceWave γ 0 σ p).1 (spaceWave γ 0 σ p).2.1 (spaceWave γ 0 σ p).2.2 := by
    simp [spaceWave,waveState,sub_eq_add_neg]
  rw [he]
  exact ⟨fun h => by rw [h],spaceWave_inj hg _ _⟩

theorem spaceWave_contact (hg : 1 < γ) (σ : ℝ) (p : ℝ × ℝ × ℝ) :
    let r := spaceWave γ 1 σ p
    flux γ (gasState γ p.1 p.2.1 p.2.2) = flux γ (gasState γ r.1 r.2.1 r.2.2) ∧
      r.2.2 - p.2.2 = σ := by
  simp [spaceWave,contact_iff hg]

theorem spaceWave_right_iff (hg : 1 < γ) (σ : ℝ) (p r : ℝ × ℝ × ℝ) :
    spaceWave γ 2 σ p = r ↔
      waveState γ 1 r.1 r.2.1 r.2.2 (-σ) = gasState γ p.1 p.2.1 p.2.2 := by
  constructor
  · rintro rfl
    simp [spaceWave,waveState]
  intro h
  let l := (r.1 + -σ, r.2.1 + 1*(exp r.1 / acousticC γ r.1 r.2.2)*wavePsi γ (-σ),
    r.2.2 + jump γ (max (-σ) 0))
  rw [← spaceWave_inj hg l p h]
  simp [spaceWave,l]

end Glass
