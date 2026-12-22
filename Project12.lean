import Reverse12
import Paper.Sections.ProjectedRow

/-! The a,k row of (7.11), with the new non-dyadic schedule.
We use the induced infinity norm for matrices and radial projection.
All estimates depending on the wave dynamics are explicit inputs. -/
noncomputable section
namespace Glass.Reverse12
open MeasureTheory Set
open scoped Matrix.Norms.Operator
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {hN : 0 < N} {z Y : ℕ → ℝ}
    {b σ A C K L a y W ω p q : ℝ} {D T : GasMatrix}

/-- Local hypotheses at a point of the contact cell of centre y.
The generator bound is needed only on the support of the acoustic label.
A is the sum of W over all cells. -/
structure CellPoint {N : ℕ} (hN : 0 < N) (z Y : ℕ → ℝ)
    (b σ A C K L a y W ω p q : ℝ) (D T : GasMatrix) : Prop where
  left : -1/8 ≤ y
  right : y ≤ 9/8
  acoustic : 0 ≤ p
  contact : 0 ≤ q
  bracket : a*p*q ≤ ‖T‖
  cut : 0 < p → ω*‖D‖ ≤ K*W*(theta hN z Y y)^16
  birth : 0 < p → ∀ i, 1 ≤ i → i ≤ N → 6*theta hN z Y y ≤ y-Y i →
    (b/(i:ℝ)^2)^3 * targetMass b σ A W y z i ≤ L*(ω*q)

structure Bounds (b σ A C K L a ω : ℝ) : Prop where
  width : 0 < ω
  strength : 0 < b
  scale : 0 < σ
  total : 0 ≤ A
  weightCoeff : 0 ≤ C
  cutCoeff : 0 ≤ K
  budget : A ≤ C*(σ*b^3)^2
  small : (K*800^8*((1+C)*L))*σ ≤ a/2

theorem CellPoint.dichotomy (e : CellPoint hN z Y b σ A C K L a y W ω p q D T)
    (hz : Schedule z) (h : Bounds b σ A C K L a ω) (hW : 0 ≤ W) :
    (100/(N:ℝ) < theta hN z Y y → ‖p • D‖ ≤ ‖T‖/2) ∧
    (theta hN z Y y ≤ 100/(N:ℝ) →
      ‖p • D‖ ≤ (K*(100/(N:ℝ))^16)*p*W/ω) := by
  rw [norm_smul,Real.norm_of_nonneg e.acoustic]
  rcases e.acoustic.eq_or_lt with hp | hp
  · rw [← hp]
    simp
    intro _
    positivity
  have hc := e.cut hp
  have h1 : ω*|‖D‖| ≤ K*W*(theta hN z Y y)^16 := by
    rwa [abs_of_nonneg (norm_nonneg _)]
  obtain ⟨hlarge,hsmall⟩ := hz.cut_from_masses e.left e.right h.width hW h.cutCoeff
    h.strength h.scale h.total h.weightCoeff h.budget h1 (e.birth hp)
  simp only [abs_of_nonneg (norm_nonneg _)] at hlarge hsmall
  constructor
  · intro ht
    calc
      _ ≤ p*(a/2*q) := mul_le_mul_of_nonneg_left
        ((hlarge ht).trans (mul_le_mul_of_nonneg_right h.small e.contact)) hp.le
      _ = a*p*q/2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right e.bracket (by norm_num)
  · intro ht
    apply (le_div_iff₀ h.width).mpr
    calc
      _ = p*(ω*‖D‖) := by ring
      _ ≤ p*(K*W*(100/(N:ℝ))^16) := mul_le_mul_of_nonneg_left (hsmall ht) hp.le
      _ = _ := by ring

/-- The literal a,k system has a unique solution with the positive sign,
the y bound and the unprojected residual bound, in the same coordinates.
The matrix solve and allocation lemmas are imported from ProjectedRow. -/
theorem CellPoint.solve_ak {γ V h l u o r B w : ℝ} {Z : ℝ → GasMatrix}
    {M O S : GasMatrix}
    (e : CellPoint hN z Y b σ A C K L a y W ω p q D T)
    (hz : Schedule z) (hb : Bounds b σ A C K L a ω) (hW : 0 ≤ W)
    (hg : 1 < γ) (hc : ColumnControl γ V h Z) (hh : 0 < h)
    (hl : MassColumn γ V Z 1 0 (-1) l u M)
    (ho : MassColumn γ V Z (-1) 0 (-1) o r O)
    (hs : MassColumn γ V Z 0 (-1) 0 (-1) (-1) S)
    (ha : 0 < a) (hB : 0 < B) (hw : w ∈ Icc (a*p*q) (B*p*q))
    (ht : T = triLie 0 (-w) 0) (hd : D = gasGenerator γ 0 (D 2 2) (D 0 1)) :
    ∃ f v : ℝ, f • (M+O) + v • S = T - clipBall (‖T‖/2) (p • D) ∧
      (∀ F U : ℝ, F • (M+O) + U • S = T - clipBall (‖T‖/2) (p • D) → F = f ∧ U = v) ∧
      a/(12*h)*(p*q) ≤ f ∧ f ≤ 2*B/h*(p*q) ∧ |v| ≤ 18*h*|f| ∧
      (100/(N:ℝ) < theta hN z Y y → f • (M+O) + v • S = T - p • D) ∧
      ‖(f • (M+O) + v • S) - (T - p • D)‖ ≤ (K*(100/(N:ℝ))^16)*p*W/ω := by
  have he : T = triLie 0 (-(1:ℝ)*w) 0 := by simpa using ht
  obtain ⟨f,v,eq,unique,hlo,hhi,hv,_⟩ := hc.projected hg hh (Or.inl (rfl : (0:ℝ) = 0))
    hl ho ho hs (Or.inl rfl) ha hB e.acoustic e.contact hw he (cut_coordinate_smul p hd)
  simp only [rowColumn,add_zero,one_smul,zero_smul,sub_zero,one_mul] at eq unique hlo hhi
  obtain ⟨hlarge,hsmall⟩ := e.dichotomy hz hb hW
  refine ⟨f,v,eq,unique,hlo,hhi,hv,fun hθ => eq.trans (by rw [clipBall_id (hlarge hθ)]),?_⟩
  rw [eq,sub_sub_sub_cancel_left]
  rcases lt_or_ge (100/(N:ℝ)) (theta hN z Y y) with hθ | hθ
  · rw [clipBall_id (hlarge hθ),sub_self,norm_zero]
    have := hb.cutCoeff
    have := hb.width
    have := e.acoustic
    positivity
  · exact (projectionLoss_le (by positivity) _).trans (hsmall hθ)



variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Integrate the discrepancy of the actual radial projection over all
cells, times, and rightward labels. The inputs are the local wave estimates,
measurability and the vertical bound of (8.4). No last-generation dyadic
hypothesis occurs. Cell weights have their actual sum as the denominator. -/
theorem Schedule.integrated_projection {V H B : ℝ} {w y₀ : κ → ℝ}
    {X : ℝ → ℕ → ℝ} {I : κ → Set ℝ}
    {r : ι → ℝ → ℝ → ℝ} {s : κ → ℝ → ℝ → ℝ}
    {U G : κ → ι → ℝ → ℝ → GasMatrix}
    (hz : Schedule z) (hb : Bounds b σ (∑ k, w k) C K L a ω)
    (hW : ∀ k, 0 ≤ w k) (hv : 0 ≤ V) (hB : 0 ≤ B)
    (hI : ∀ k, MeasurableSet (I k)) (hvol : ∀ k, volume (I k) = ENNReal.ofReal ω)
    (hq : ∀ k, ∀ x ∈ I k, IntegrableOn (fun t => ∑ j, r j t x) (Ioo 0 H) ∧
      (∫ t in Ioo 0 H, ∑ j, r j t x) ≤ B*V)
    (hm : ∀ k j, Measurable (fun v : ℝ × ℝ => ‖G k j v.2 v.1‖))
    (hu : ∀ k j, Measurable (fun v : ℝ × ℝ => ‖r j v.2 v.1 • U k j v.2 v.1‖))
    (he : ∀ k, ∀ x ∈ I k, ∀ t ∈ Ioo 0 H, ∀ j,
      CellPoint hN z (X t) b σ (∑ k, w k) C K L a (y₀ k) (w k) ω
        (r j t x) (s k t x) (U k j t x) (G k j t x)) :
    let F := fun k => projectionTotal (fun j t x => ‖G k j t x‖/2)
      (fun j t x => r j t x • U k j t x)
    (∑ k, ∫ x in I k, ∫ t in Ioo 0 H, F k t x) =
      (∑ k, ∫ t in Ioo 0 H, ∫ x in I k, F k t x) ∧
    (∑ k, ∫ x in I k, ∫ t in Ioo 0 H, F k t x) ≤
      (K*(100/(N:ℝ))^16)*B*C*V*(σ*b^3)^2 := by
  intro F
  have hK := hb.cutCoeff
  have hpos (k j t x) : 0 ≤ ‖G k j t x‖/2 := by positivity
  apply projection_cost (R := fun k j t x => ‖G k j t x‖/2)
    (D := fun k j t x => r j t x • U k j t x) (Q := fun t x => ∑ j, r j t x)
    hI hvol hb.width (by positivity) hB hv hW hb.budget hq
  · intro k
    exact (projectionTotal_measurable (R := fun j t x => ‖G k j t x‖/2)
      (D := fun j t x => r j t x • U k j t x) (hpos k)
      (fun j => (hm k j).div_const 2) (hu k)).aestronglyMeasurable
  · intro k x hx t ht
    apply projectionTotal_density (q := fun j => r j t x) (fun j => hpos k j t x)
      hb.width (by positivity) (hW k) (fun j => (he k x hx t ht j).acoustic) le_rfl
    intro j
    obtain ⟨hbig,hsmall⟩ := (he k x hx t ht j).dichotomy hz hb (hW k)
    exact (lt_or_ge (100/(N:ℝ)) (theta hN z (X t) (y₀ k))).imp hbig hsmall

/-- First row of (7.11) with the same solution in the entropy identity (7.13).
Flag e = 0 models an unassigned interaction. -/
theorem solve_ad {γ V h m n e B t : ℝ} {Z : ℝ → GasMatrix}
    {M O I S : GasMatrix}
    (hg : 1 < γ) (hc : ColumnControl γ V h Z) (hh : 0 < h) (he : e = 0 ∨ e = 1)
    (hl : MassColumn γ V Z 1 0 (-1) 0 (4*shockCoeff γ*m^2) M)
    (ho : MassColumn γ V Z (-1) 0 (-1) 0 0 O)
    (hi : MassColumn γ V Z (-1) 0 (-1) (-deriv (jump γ) n) (-deriv (jump γ) n) I)
    (hs : MassColumn γ V Z 0 (-1) 0 (-1) (-1) S)
    (ha : 0 < a) (hB : 0 < B) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : t ∈ Icc (a*p*q) (B*p*q)) :
    ∃ f v : ℝ, f • rowColumn e M O I + v • S = triLie 0 (-t) 0 ∧
      (∀ F U : ℝ, F • rowColumn e M O I + U • S = triLie 0 (-t) 0 → F = f ∧ U = v) ∧
      a/(12*h)*(p*q) ≤ f ∧ f ≤ 2*B/h*(p*q) ∧ |v| ≤ 18*h*|f| ∧
      v = M 2 2*f + e*deriv (jump γ) n*f ∧ 0 ≤ M 2 2 ∧ M 2 2 ≤ 4*shockCoeff γ*m^2 := by
  have ht' : 0 ≤ t := (show 0 ≤ a*p*q by positivity).trans ht.1
  have hz : |(0:ℝ)| ≤ t/2 := by simp only [abs_zero]; positivity
  obtain ⟨f,v,eq,unique,hlo,hhi,hv,_⟩ := hc.solve hg hh he hl ho hi hs
    (Or.inl (rfl : (1:ℝ) = 1)) ha hB hp hq ht hz hz
  simp only [neg_one_mul,add_zero,one_mul] at eq unique hlo hhi
  have hf : 0 ≤ f := (show 0 ≤ a/(12*h)*(p*q) by positivity).trans hlo
  have hrow := (hc.equation hg hl ho hi hs e (-t) 0 f v).mp eq
  have hy := (hc.designated hl ho hi hs hf hrow).1
  simp only [gasGenerator,mul_zero,zero_add] at eq unique
  exact ⟨f,v,eq,unique,hlo,hhi,hv,hy,(hc hl).2.2.1⟩

/-- Unlike the single payer of the older construction, the k,d row in (7.11)
uses an average of compensator columns. We average the columns *before*
solving for the two rates. -/
theorem solve_kd {γ V h c d B t : ℝ} {Z : ℝ → GasMatrix}
    {M : ι → GasMatrix} {O S : GasMatrix} {l u w : ι → ℝ}
    (hg : 1 < γ) (hc : ColumnControl γ V h Z) (hh : 0 < h)
    (hl : ∀ i, MassColumn γ V Z 1 0 (-1) (l i) (u i) (M i))
    (ho : MassColumn γ V Z (-1) 0 (-1) c d O)
    (hs : MassColumn γ V Z 0 (-1) 0 (-1) (-1) S)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (ha : 0 < a) (hB : 0 < B) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : t ∈ Icc (a*p*q) (B*p*q)) :
    let P := (∑ i, w i • M i) + O
    ∃ f v : ℝ, f • P + v • S = triLie 0 t 0 ∧
      (∀ F U : ℝ, F • P + U • S = triLie 0 t 0 → F = f ∧ U = v) ∧
      a/(12*h)*(p*q) ≤ -f ∧ -f ≤ 2*B/h*(p*q) ∧ |v| ≤ 18*h*|f| := by
  intro P
  let R := gasGenerator γ 1 0 (-h)
  have hm : ‖(∑ i, w i • M i) - R‖ ≤ min (h/16) (1/4) := by
    have hlin : ∑ i, w i • (M i - R) = (∑ i, w i • M i) - R := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hsum,one_smul]
    rw [← hlin]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, w i * min (h/16) (1/4) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (by simpa [R] using (hc (hl i)).1) (hw i)
      _ = _ := by rw [← Finset.sum_mul,hsum,one_mul]
  have hO : ‖O - gasGenerator γ (-1) 0 (-h)‖ ≤ min (h/16) (1/4) := by
    simpa using (hc ho).1
  have hS : ‖S - gasGenerator γ 0 (-1) 0‖ ≤ min (h/16) (1/4) := by
    simpa using (hc hs).1
  have hn : NearCrossing h (P 0 1) (S 0 1) (P 2 2) (S 2 2) := by
    simpa [P,rowColumn] using
      row_near hh le_rfl (Or.inl (rfl : (0:ℝ) = 0)) hm hO hO hS
  have hfull (f v : ℝ) : f • P + v • S = triLie 0 t 0 ↔
      crossingEq (P 0 1) (S 0 1) (P 2 2) (S 2 2) t 0 f v := by
    let U := f • P + v • S
    have h₁ : U 0 1 = P 0 1 * f + S 0 1*v := by simp [U,mul_comm]
    have h₂ : U 2 2 = P 2 2 * f + S 2 2*v := by simp [U,mul_comm]
    rw [crossingEq,← h₁,← h₂]
    change U = _ ↔ _
    constructor
    · intro e
      rw [e]
      exact ⟨rfl,rfl⟩
    rintro ⟨e₁,e₂⟩
    let D := fun i => f • rowColumn 0 (M i) O O + v • S
    have hD (i) : D i = gasGenerator γ 0 (D i 2 2) (D i 0 1) := by
      apply (hc.equation hg (hl i) ho ho hs _ _ _ _ _).mpr
      simp [D,crossingEq,mul_comm]
    have hU : (∑ i, w i • D i) = U := by
      simp only [D,rowColumn,add_zero,one_smul,zero_smul,sub_zero,smul_add,
        Finset.sum_add_distrib,U,P]
      have aux (i) : w i • f • M i = f • w i • M i := smul_comm _ _ _
      simp_rw [aux]
      rw [← Finset.smul_sum,← Finset.sum_smul,← Finset.sum_smul,hsum,one_smul,one_smul]
    have he := cut_coordinate_sum w hD
    dsimp only at he
    rw [hU,e₁,e₂] at he
    simpa [gasGenerator] using he
  rw [mul_assoc,mul_assoc B] at ht
  have ht' : 0 ≤ t := (show 0 ≤ a*(p*q) by positivity).trans ht.1
  have hz : |(0:ℝ)| ≤ t/2 := by simp only [abs_zero]; positivity
  obtain ⟨f,v,he,hu,_,_,hlo,hhi,hv⟩ := hn.solve_signed
    (Or.inr (rfl : (-1:ℝ) = -1)) ha hB hp hq ht.1 ht.2 hz hz
  simp only [neg_neg,one_mul,add_zero,neg_one_mul] at he hu hlo hhi
  exact ⟨f,v,(hfull f v).mpr he,fun F U e => hu F U ((hfull F U).mp e),hlo,hhi,hv⟩

end Glass.Reverse12

#print axioms Glass.Reverse12.solve_ad
#print axioms Glass.Reverse12.solve_kd

#print axioms Glass.Reverse12.schedule_exists
#print axioms Glass.Reverse12.Schedule.first_hit
#print axioms Glass.Reverse12.Schedule.cut_from_masses
#print axioms Glass.Reverse12.Schedule.terminal_drop
#print axioms Glass.Reverse12.CellPoint.solve_ak
#print axioms Glass.Reverse12.Schedule.integrated_projection

