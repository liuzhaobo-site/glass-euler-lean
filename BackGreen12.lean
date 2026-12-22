import Green12
import Paper.Sections.Travel

/-! Restore the time variable in the postshock solution. The backward
extension is only used to apply the continuous layer formula. -/
noncomputable section
open Set Real MeasureTheory Filter Metric
open scoped ContDiff Topology
namespace Glass.Green12
open New12 ForwardGrid FinishStrip12
section Extension
variable {γ b a c C : ℝ} {n : ℕ} {u : Fin (n+1) → ℝ × ℝ} {Q V S : CellMeans n}
  {q v : Tilt.Plane → ℝ}

def continued (γ b a : ℝ) (q v : Tilt.Plane → ℝ) (S : CellMeans n) : Path :=
  fun t x => field γ q v S (max (t-a) (line 6 (d γ b) x)) x

theorem bounds (hg : 1 < γ) (hb : 0 < b) (a : ℝ) (ha : 0 ≤ a)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ line (a+6) (d γ b) x ∧ line (a+6) (d γ b) x + 1 ≤ a+8 := by
  have h : 0 < d γ b := div_pos one_pos (chi_pos hg b)
  have h₁ : d γ b ≤ 1 := inv_chi_le hg hb
  have he := mul_nonneg h.le (sub_nonneg.mpr hx.2)
  have he' := mul_le_of_le_one_right h.le (show 1-x ≤ 1 by linarith [hx.1])
  unfold line
  constructor <;> linarith

theorem continued_graph (γ b a : ℝ) (q v : Tilt.Plane → ℝ) (S : CellMeans n) :
    graph (a+6) (d γ b) (continued γ b a q v S) = JumpDefect12.back γ b q v S := by
  funext x
  unfold graph continued JumpDefect12.back
  rw [show line (a+6) (d γ b) x - a = line 6 (d γ b) x by unfold line; ring,
      max_self,show line 6 (d γ b) x = 6+(1-x)/chi γ b by unfold line d; ring]

theorem continued_rear (g : MatchedGrid γ b c u Q V S) (H : Finished γ b C Q V S q v)
    (_ha : 0 ≤ a) :
    Rear γ (a+6) (d γ b) (a+12) (continued γ b a q v S) := by
  let P := fun z : ℝ × ℝ => field γ q v S z.1 z.2
  let m := fun z : ℝ × ℝ => (max (z.1-a) (line 6 (d γ b) z.2),z.2)
  have hm : Continuous m := by unfold m line; fun_prop
  have he (z : ℝ × ℝ) (hz : z ∈ Rect (a+12)) :
      Tilt.SolvesAt γ P ((m z).2,(m z).1) := by
    have hb := (bounds g.gas g.strength 0 le_rfl _ hz.2).2
    have ht : line 6 (d γ b) z.2 ≤ 12 := by rw [zero_add] at hb; linarith
    exact (H.solution.euler g.gas _ (inside g le_rfl hz.2.2 (le_max_right _ _)
      (max_le (by linarith [hz.1.2]) ht))).1
  refine ⟨fun z hz => ?_, fun z hz => (he z hz).2.1, ?_⟩
  · have hc : ContinuousAt P (m z) := (he z hz).1.continuousAt
    exact (hc.comp hm.continuousAt).continuousWithinAt
  intro z hz hs
  have hh := he z ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have h' (w : ℝ × ℝ) (h : 0 < gap (a+6) (d γ b) w) :
      m w = w + (-a,0) := by
    unfold gap line at h
    change (max (w.1-a) (6+d γ b*(1-w.2)),w.2) = (w.1 + -a,w.2 + 0)
    rw [max_eq_left (by linarith), sub_eq_add_neg,add_zero]
  rw [h' z hs] at hh
  have hEq : (fun w : ℝ × ℝ => continued γ b a q v S w.1 w.2) =ᶠ[𝓝 z]
      (fun w => P (w + (-a,0))) := by
    filter_upwards [(gap_smooth (a+6) (d γ b)).continuous.continuousAt.eventually
      (lt_mem_nhds hs)] with w hw
    exact congrArg P (h' w hw)
  change ContDiffAt ℝ 1 (fun w : ℝ × ℝ => continued γ b a q v S w.1 w.2) z ∧ _
  refine ⟨?_,(he z ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩).2.1,?_⟩
  · have hd : ContDiffAt ℝ 1 P (z + (-a,0)) := hh.1
    have hc : ContDiffAt ℝ 1 (fun w : ℝ × ℝ => w + (-a,0)) z := by fun_prop
    exact (hd.comp (f := fun w : ℝ × ℝ => w + (-a,0)) z hc).congr_of_eventuallyEq hEq
  simp only [hEq.fderiv_eq,fderiv_comp_add_right]
  change _ + fderiv ℝ (flux γ) (P (m z)) _ = _
  rw [h' z hs]
  exact hh.2.2


def joined (γ b a : ℝ) (U : Path) (q v : Tilt.Plane → ℝ) (S : CellMeans n) :=
  splice (a+6) (d γ b) U (continued γ b a q v S)

theorem restored (γ b a : ℝ) (U : Path) (q v : Tilt.Plane → ℝ) (S : CellMeans n)
    (t x : ℝ) :
    joined γ b a U q v S t x =
      if a+(6+(1-x)/chi γ b) < t then field γ q v S (t-a) x else U t x := by
  have he : line (a+6) (d γ b) x = a+(6+(1-x)/chi γ b) := by unfold line d; ring
  simp only [joined,splice,gap,he,sub_pos]
  split
  · next h =>
    unfold continued
    rw [max_eq_left (show line 6 (d γ b) x ≤ t-a by
      rw [show line 6 (d γ b) x = 6+(1-x)/chi γ b by unfold line d; ring]
      linarith)]
  rfl

theorem endpoints {U : Path} (g : MatchedGrid γ b c u Q V S) (H : Finished γ b C Q V S q v)
    (ha : 0 ≤ a) :
    let W := joined γ b a U q v S
    SliceEq 1 (W 0) (U 0) ∧
      SliceEq 1 (W (a+12)) (fun x => gasState γ (Q 0) (V 0) (middleInterp S x)) ∧
        StationaryTrace γ (W (a+12)) := by
  have hl : SliceEq 1 (joined γ b a U q v S 0) (U 0) := by
    unfold SliceEq dx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := (bounds g.gas g.strength a ha x (Ioo_subset_Icc_self hx)).1
    simp [joined,splice,gap,h]
  have hr : SliceEq 1 (joined γ b a U q v S (a+12)) (field γ q v S 12) := by
    unfold SliceEq dx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := (bounds g.gas g.strength a ha x (Ioo_subset_Icc_self hx)).2
    rw [restored,ite_eq_left,show a+12-a = 12 by ring]
    rw [show a+(6+(1-x)/chi γ b) = line (a+6) (d γ b) x by unfold line d; ring]
    linarith
  obtain ⟨p,V',hh⟩ := H.terminal.2
  refine ⟨hl,EventuallyEq.trans hr H.terminal.1,p,V',?_⟩
  filter_upwards [hh,show ∀ᵐ x ∂dx 1, joined γ b a U q v S (a+12) x =
    field γ q v S 12 x from hr] with x hx hx'
  rwa [hx']

end Extension


open IncidentStrip12 New12.Trains

theorem joined_bound {γ : ℝ} (hg : 1 < γ) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧
    ∀ {n : ℕ} {a ρ b c C : ℝ} {f : Profile} {q v : Tilt.Plane → ℝ} {U : Path},
    0 ≤ a → 0 < n → 0 < b → b ≤ 1/8 → 0 < ρ → ρ ≤ ε → Near 1 (reference γ) ρ f →
    Small n γ b f →
    MatchedGrid γ b c (pairs n γ f) (Q n γ b f) (V n γ b f) (S n γ b f) →
    ‖adjacent (S n γ b f)‖ ≤ 1 →
    Finished γ b C (Q n γ b f) (V n γ b f) (S n γ b f) q v →
    Admissible γ 1 (a+8) U →
    ∀ {φ : Test} {B : ℝ}, IsTest 1 (a+12) φ → (∀ z, |φ z| ≤ B) →
    HasTrace γ (a+6) (d γ b) (a+8) U f φ →
    let W := joined γ b a U q v (S n γ b f)
    let J := L*(ρ+‖adjacent (S n γ b f)‖)/(n+1:ℝ) * B
    (∀ i : Fin 3, |weak 1 (a+12) W (fun u => u i) (fun u => flux γ u i) φ| ≤ J) ∧
    ((∀ z, 0 ≤ φ z) → weak 1 (a+12) W (entropy γ) (fun _ => 0) φ ≤ J) := by
  obtain ⟨ε,L,hε,hL,he⟩ := JumpDefect12.residual hg
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨r,hr,hk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds (show reference γ ∈ {u | Physical γ u} from hp))
  refine ⟨min ε r,L,lt_min hε hr,hL,?_⟩
  intro n a ρ b c C f q v U ha hn hb hb' hρ hρ' hf hs gm ht H hu φ B hφ hB htr
  obtain ⟨h₁,h₂⟩ := he hn hb hb' hρ (hρ'.trans (min_le_left _ _)) hf hs gm ht H
  have hmem : ∀ᵐ x ∂dx 1, f x ∈ closedBall (reference γ) r := by
    filter_upwards [near_ae hρ.le hf] with x hx
    rw [mem_closedBall,dist_eq_norm_sub]
    exact hx.trans (hρ'.trans (min_le_right _ _))
  have heq := continued_graph γ b a q v (S n γ b f)
  have hh := green hg (b := b) (d := d γ b) rfl (bounds hg hb a ha) (T := a+12) (by linarith)
    hu (continued_rear gm H ha) (isCompact_closedBall _ _) hk hf.1 hmem hφ hB htr (by
      rw [heq]
      exact h₁)
  dsimp only at hh
  rw [heq] at hh
  have hle := mul_le_mul_of_nonneg_right h₂ ((abs_nonneg _).trans (hB (0,0)))
  exact ⟨fun i => (hh.1 i).trans hle,fun hp' => (hh.2 hp').trans hle⟩

end Glass.Green12


