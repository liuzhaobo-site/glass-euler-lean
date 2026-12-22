import Records12
open Real Set
open Finset
noncomputable section
namespace Glass.TrainMesh12.Passage
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain
variable {γ ε D C L V r c b : ℝ} {K : Set Point} {n m : ℕ}
  {d : TrainData n c b} {U : Path} {X : ℝ → ℝ}
  (a : Passage d K γ (r*mesh m) ε C L V (mesh m/2) r m U X)

theorem marking_budget (H : Box γ D ε K)
    {B : ℝ} (hB : 0 < B) (hC : 0 < C) (hL : 0 < L)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ 1) (hv : 0 ≤ V) (hv' : V ≤ B*(c*b))
    (hr : r = scale C D L B*√c*b)
    (hε : (D+1)*(2*((8+B)*b)) ≤ D*ε)
    (hsmall : 2*((8+B)*b) ≤ 1/2)
    (hvis : 2*(D+1)*((8+B)*b+8*C*((8+B)*b)^2) ≤ 1/16) :
      (D+1)*(2*mass a.a) ≤ D*ε ∧ 2*mass a.a ≤ 1/2 ∧
      rearCost C (a.x.b 0) a.q.main.val ≤ r ∧
      2*(D+1)*(mass (a.x.b 0) + 8*C*StartRow12.acoustic (a.x.b 0)*mass (a.x.b 0)) ≤ 1/16 := by
  have hD := H.lip.1
  have hV : V ≤ B*b := hv'.trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hb.le hc) hB.le)
  have ha : mass a.a ≤ (8+B)*b := a.mass_le.trans (by linarith only [hV])
  have hEq : mass (a.x.b 0) = mass a.a := a.p.walk.initial.symm.trans a.p.stock
  have hm := hEq.trans_le a.mass_le
  have ⟨_,_,hq⟩ := a.q.budgets (by linarith only [(Row.portion m).2]) hD.le hC.le hm
  have hq' := (small_error (hb.trans_le hbc) hc hb hbc hC.le hD.le hL.le hB.le hv hv').2.2.2
  have hrear : rearCost C (a.x.b 0) a.q.main.val ≤ r := by
    linarith only [hr,hq,hq',d.total]
  refine ⟨(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by norm_num)) (by positivity)).trans hε,
    (mul_le_mul_of_nonneg_left ha (by norm_num)).trans hsmall,hrear,?_⟩
  have hac : StartRow12.acoustic (a.x.b 0) ≤ mass (a.x.b 0) := by
    unfold StartRow12.acoustic mass
    apply sum_le_sum
    intro i _
    split <;> first | apply le_rfl | exact (sizes _).1
  have hnn : 0 ≤ mass (a.x.b 0) := sum_nonneg fun i _ => (sizes _).1
  have hM := hEq.trans_le ha
  have hProd : StartRow12.acoustic (a.x.b 0)*mass (a.x.b 0) ≤ ((8+B)*b)^2 := by
    rw [sq]
    exact mul_le_mul (hac.trans hM) hM hnn (hnn.trans hM)
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2*(D+1))).trans hvis
  linarith only [hM,mul_le_mul_of_nonneg_left hProd (by positivity : 0 ≤ 8*C)]

/-- One mesh-independent threshold controls both the marking costs
and the cubic entropy budget. -/
theorem marking_scales (H : Box γ D ε K)
    {B : ℝ} (hB : 0 < B) (hC : 0 < C) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ ∀ {b c : ℝ}, 0 < b → b ≤ α → c ≤ 1 →
      (8+B)*b ≤ 1/2 ∧ otherScale L B C*√c*b ≤ 1/2 ∧
      (D+1)*(2*((8+B)*b)) ≤ D*ε ∧ 2*((8+B)*b) ≤ 1/2 ∧
      2*(D+1)*((8+B)*b+8*C*((8+B)*b)^2) ≤ 1/16 := by
  have hD := H.lip.1
  have hε := H.small
  have hS : 0 < otherScale L B C := by unfold otherScale coeff; positivity
  let Q := 2*(D+1)*((8+B)+8*C*(8+B)^2)
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨min 1 (min ((1/2)/otherScale L B C)
    (min ((D*ε)/((D+1)*(2*(8+B)))) (min ((1/2)/(2*(8+B))) ((1/16)/Q)))),by positivity,?_⟩
  intro b c hb ha hc
  simp only [le_min_iff] at ha
  obtain ⟨hb',h₁,h₂,h₃,h₄⟩ := ha
  have h₁' := (le_div_iff₀' hS).mp h₁
  have h₂' := (le_div_iff₀' (by positivity)).mp h₂
  have h₃' := (le_div_iff₀' (by positivity)).mp h₃
  have h₄' := (le_div_iff₀' hQ).mp h₄
  refine ⟨by linarith only [h₃'],?_,by linarith only [h₂'],by linarith only [h₃'],?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hS.le
      (Real.sqrt_le_one.mpr hc)) hb.le).trans h₁'
  apply le_trans _ h₄'
  unfold Q
  rw [mul_assoc (2*(D+1))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul (8+B) (8*C*(8+B)^2),mul_pow]
  have he : b^2 ≤ b := by rw [sq]; exact mul_le_of_le_one_right hb.le hb'
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 8*C*(8+B)^2)]

end Glass.TrainMesh12.Passage

