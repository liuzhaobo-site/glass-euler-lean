import Next.CrossLabel
import Next.LabelRatio
import Mathlib.Tactic.Positivity

noncomputable section
open Set
namespace Glass.Tilt

def slopeBox (M : ℝ) (P : Labels) : Prop :=
  ∀ i p, (P i p).1 ∈ Icc (1/2 : ℝ) (3/2) ∧ |(P i p).2| ≤ M

def tangentArgs (X P : Labels) (i : Bool) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let w := P (!i) (p.1, crossLabel X i p)
  ((P i p).1,(P i p).2,w.2/w.1*(P i p).1)

variable {M : ℝ} {X P Q : Labels}

theorem slope_closed (M : ℝ) : IsClosed {P | slopeBox M P} := by
  simp only [slopeBox, ofPred_forall]
  refine isClosed_iInter (fun i => isClosed_iInter (fun p => ?_))
  have ev : Continuous (fun P : Labels => P i p) :=
    (continuous_eval_const p).comp (continuous_apply i)
  rw [ofPred_and]
  exact (isClosed_Icc.preimage ev.fst).inter (isClosed_le ev.snd.abs continuous_const)

theorem slopeBox.args_cont (h : slopeBox M P) (k : admissible M X) (i : Bool) :
    Continuous (tangentArgs X P i) := by
  let r := fun p : ℝ × ℝ => P (!i) (p.1,crossLabel X i p)
  have hr : Continuous r :=
    (P (!i)).continuous.comp (continuous_fst.prodMk (k.cross_cont i))
  have hn (p) : (r p).1 ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
      (h (!i) (p.1,crossLabel X i p)).1.1).ne'
  have hc := (P i).continuous
  exact hc.fst.prodMk (hc.snd.prodMk ((hr.snd.div hr.fst hn).mul hc.fst))

theorem slopeBox.args_bound (h : slopeBox M P) (hm : 1 ≤ M) (X : Labels)
    (i : Bool) (p : ℝ × ℝ) : ‖tangentArgs X P i p‖ ≤ 3*M := by
  let z := (p.1,crossLabel X i p)
  have h₁ := (h i p).1
  have h₂ := h (!i) z
  simp only [tangentArgs,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  refine ⟨?_,(h i p).2.trans (by linarith only [hm]),ratio_size h₁ h₂.1 h₂.2⟩
  rw [abs_le]
  constructor <;> linarith only [hm,h₁.1,h₁.2]

theorem slopeBox.args_distance (h : slopeBox M P) (k : slopeBox M Q)
    (X : Labels) (i : Bool) (p : ℝ × ℝ) :
    dist (tangentArgs X P i p) (tangentArgs X Q i p) ≤ (8*M+3)*dist P Q := by
  let z := (p.1,crossLabel X i p)
  have hm := (abs_nonneg _).trans (h i p).2
  have hle : dist P Q ≤ (8*M+3)*dist P Q :=
    le_mul_of_one_le_left dist_nonneg (by linarith only [hm])
  obtain ⟨h₁,h₂⟩ := labels_dist P Q i p
  obtain ⟨h₃,h₄⟩ := labels_dist P Q (!i) z
  simp only [tangentArgs,Prod.dist_eq,Real.dist_eq,max_le_iff]
  exact ⟨h₁.trans hle,h₂.trans hle,ratio_distance (h i p).1 (h (!i) z).1
    (h (!i) z).2 (k i p).1 (k (!i) z).1 (k (!i) z).2 h₁ h₃ h₄⟩

end Glass.Tilt
