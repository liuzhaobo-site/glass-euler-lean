import Next.GasGerm
import Next.ChartDataLine

noncomputable section
open Real Set Filter
open scoped Topology
namespace Glass.Tilt

def decode (γ : ℝ) (S : ℝ → ℝ) (p : Args) :=
  gasState γ (orderedQ γ S true p) (gapSpeed p.2.1 p.2.2) (S p.1)

def restartSafe (γ d r : ℝ) (S : ℝ → ℝ) (A : Set State) (i : Bool) (p : Args) :=
  validArgs γ r S i p ∧ (gasVelocity γ r S i p).1 < 2/(d-r) ∧
  (i = true → decode γ S p ∈ A)

variable {γ d r : ℝ} {S : ℝ → ℝ} {A : Set State} {p : Args} {i : Bool}

theorem restartSafe.valid (h : restartSafe γ d r S A i p) (hk : r < d) :
    validArgs γ d S i p := by
  refine ⟨h.1.1,h.1.2.trans_le ?_⟩
  exact add_le_add_left hk.le _

theorem decode_reg (hg : 1 < γ) (hs : ContDiff ℝ 2 S) (h : p.2.2 < p.2.1) :
    ContDiffAt ℝ 1 (decode γ S) p := by
  have hS : ContDiff ℝ 1 S := hs.of_le (by norm_num)
  have h₀ := zero_lt_one.trans hg
  have ha := (alpha_bounds hg).1
  have hh := sub_pos.mpr h
  have hn : (p.2.1-p.2.2)/2 * (√γ*alpha γ) ≠ 0 := by positivity
  have hq : ContDiffAt ℝ 1 (orderedQ γ S true) p := by
    unfold orderedQ
    simp only [ite_true,gapPressure]
    fun_prop (disch := exact hn)
  have ht : ContDiffAt ℝ 1 (fun z : Args =>
      triple (gasTau γ (orderedQ γ S true z) (S z.1))
        (gapSpeed z.2.1 z.2.2) (exp (orderedQ γ S true z))) p := by
    apply (contDiffAt_piLp _).mpr
    intro j
    fin_cases j
    · exact (((hS.contDiffAt.comp p contDiffAt_fst).sub hq).div_const γ).exp
    · exact (contDiffAt_snd.fst.add contDiffAt_snd.snd).div_const _
    · exact hq.exp
  exact ((conserved_smooth γ).of_le (by decide)).contDiffAt.comp p ht

theorem restartSafe.near (h : restartSafe γ d r S A i p)
    (hg : 1 < γ) (hs : ContDiff ℝ 2 S) (ha : IsOpen A) :
    ∀ᶠ z in 𝓝 p, restartSafe γ d r S A i z := by
  have h₁ := validArgs_near hg hs i h.1
  have h₂ := (gasVelocity_reg hg hs i h.1).continuousAt.fst.eventually (gt_mem_nhds h.2.1)
  have h₃ : ∀ᶠ z in 𝓝 p, i = true → decode γ S z ∈ A := by
    by_cases hi : i = true
    · subst i
      have hm := (decode_reg hg hs (p := p) h.1.1).continuousAt (ha.mem_nhds (h.2.2 rfl))
      exact Filter.Eventually.mono hm (fun _ hx _ => hx)
    · exact Eventually.of_forall fun _ hi' => (hi hi').elim
  exact h₁.and (h₂.and h₃)

end Glass.Tilt

