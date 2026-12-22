import TrainMesh12
import Shock12

noncomputable section
open Finset
namespace Glass.TrainMesh12.Layout
open New12 Initial12 Interaction12 Evolution12 Walk12.Chain StartRow12
variable {γ D δ ε C X b c L V η : ℝ} {K : Set Point} {n : ℕ}
    {d : TrainData n c b} {a : SlabData} (p : Layout d L V η a)

theorem noise_bound :
    rightBudget a p.main.val ≤ 4*L*b^2+V := by
  refine le_trans (le_of_eq ?_) p.small
  unfold rightBudget noise
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  simp [Walk12.fam,or_comm]

theorem rear_bound : Walk12.Chain.other true a p.main.val ≤
    4*L*b^2+V + (L*b^2 + 2*∑ i,d.w i + V) := by
  refine le_trans ?_ (add_le_add p.small p.extra)
  unfold Walk12.Chain.other noise rest
  rw [sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hn := (sizes (a.f i)).1
  have he : i.val ≠ p.main.val ↔ i ≠ p.main := not_congr Fin.ext_iff.symm
  simp only [true_implies,he]
  split_ifs <;> first | linarith | tauto

include p in
theorem positive_bound (hη : η ≤ 1/2) : residual a ≤ V := by
  apply le_trans _ p.plus
  rw [Walk12.Chain.residual,rightPlus,sum_filter]
  apply sum_le_sum
  intro i _
  have hn := (sizes (a.f i)).1
  split
  next hi =>
    have hf : family (a.f i) = 2 ∧ shock (a.f i) = none := by
      have hx := hi.1
      cases e : a.f i with
      | auxiliary z => simp [e,orientation,family] at hx
      | wave z k u =>
        rw [e] at hx
        fin_cases k <;> simp [orientation,family,shock] at hx ⊢
        exact le_of_not_gt fun hu => (by norm_num : (-1:ℝ) ≠ 1) (hx hu)
    rw [ite_eq_left (And.intro (lt_of_le_of_lt hη hi.2) hf)]
  split <;> first | exact hn | exact le_rfl




theorem front_label : orientation (a.f p.main) = -1 := by
  simp [orientation,p.front.1,p.front.2.1]

theorem start (hη : η ≤ 1/2) : 2 ≤ slabPos a 0 p.main := by
  linarith only [hη,(abs_le.mp p.front.2.2.2).1]

theorem budgets (hη : η ≤ 1/2) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hm : mass a ≤ 8*b+V) :
    let q := 8*C*(8*b+V)^2
    leakage C a ≤ 3*q+V ∧
    frontCost D C a p.main.val ≤ (D+1)*(4*L*b^2+V+q) ∧
    rearCost C a p.main.val ≤ 4*L*b^2+V+(L*b^2+2*∑ i,d.w i+V)+q := by
  intro q
  have hn : 0 ≤ mass a := sum_nonneg fun _ _ => (sizes _).1
  have ha : acoustic a ≤ mass a := by
    unfold acoustic mass
    apply sum_le_sum
    intro i _
    split
    · exact (sizes _).1
    exact le_rfl
  have hq : smallCost C a ≤ q := by
    unfold smallCost q
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ha.trans hm) hm hn (hn.trans hm)) (by positivity)
  refine ⟨?_,mul_le_mul_of_nonneg_left (add_le_add p.noise_bound hq) (by positivity),
    add_le_add p.rear_bound hq⟩
  unfold leakage
  exact add_le_add (by unfold smallCost at hq; linarith only [hq]) (p.positive_bound hη)

open Walk12
theorem control {x : Chain} {m B : ℕ}
    (g : x.Base γ δ ε C X K B) (sel : g.Selected m) (H : Box γ D ε K)
    (p₀ : Layout d L V η (x.b 0))
    (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1) (hm : mass (x.b 0) ≤ 8*b+V)
    (hη : η ≤ 1/2) (hb : b ∈ Set.Icc (0:ℝ) (1/8))
    {r : ℝ} (hr : r ≤ 1/16) (hd : δ ≤ r) (hgap : 2*r < b)
    (hL : L*b^2 ≤ r)
    (hh : let q := 8*C*(8*b+V)^2
          3*q+V ≤ r ∧ (D+1)*(4*L*b^2+V+q) ≤ r ∧
          4*L*b^2+V+(L*b^2+2*Real.sqrt c*b+V)+q ≤ r)
    (k : ℕ) (hk : k ≤ x.n) (ht : x.t k ≤ 2) :
    0 < g.labels.weight (g.key p₀.main) k ∧
    ∃ l : Fin (x.b k).m, g.labels.loc k (g.key p₀.main) = l.val ∧
      orientation ((x.b k).f l) = -1 ∧ |size ((x.b k).f l) - b| ≤ 2*r ∧
      ‖(x.b k).p (l.val+1)-base γ‖ ≤ r ∧ |(x.b k).s l - chi γ b| ≤ 7*r := by
  obtain ⟨h₁,h₂,h₃⟩ := p₀.budgets hη H.lip.1.le hc hm
  have ha := h₂.trans hh.2.1
  have hu := h₃.trans (le_trans (by linarith only [d.total] :
    4*L*b^2+V+(L*b^2+2*∑ i,d.w i+V)+8*C*(8*b+V)^2 ≤
    4*L*b^2+V+(L*b^2+2*Real.sqrt c*b+V)+8*C*(8*b+V)^2) hh.2.2)
  obtain ⟨l,hl,ho,hw,hf,hv⟩ := g.actual_speed sel H H.gas hc hs p₀.main p₀.front_label
    (p₀.start hη) k hk ht hb hr hd (h₁.trans hh.1) ha hu
    (p₀.front.2.2.1.trans (by linarith only [hL])) hgap
  have hleak := h₁.trans hh.1
  have hw' : |size ((x.b 0).f p₀.main)-b| ≤ r := p₀.front.2.2.1.trans (by linarith only [hL])
  have hbig : leakage C (x.b 0) < size ((x.b 0).f p₀.main) := by
    linarith only [hleak,(abs_le.mp hw').1,hgap]
  exact ⟨(g.main_wave sel hc hs p₀.main p₀.front_label (p₀.start hη) hbig k hk ht).1,
    l,hl,ho,hw,hf.trans ha,hv⟩

end Glass.TrainMesh12.Layout
