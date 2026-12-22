import CreditPoint12
import CreditGeometry12
import BirthCredit12

/-! Apply both weighted inequalities to the same actual rows of a
fixed reverse run. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted.RateMap
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T K b σ C t x w a δ η : ℝ} {L N n m : ℕ} {F : MeshRun (Fin L) κ ν N n H}
    {H₀ φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {hm : 0 < m}
    {S : Finset κ} {J : Finset (Fin L)} {M : Schedule H N S J}
    {r : Fin (10*N) ≃ ν} {D : Fin L → κ → ℝ} {y : ν → ℝ}
    {B U : Fin L → ℝ} {bad : Fin L → Finset (Fin L)} {R : ν → ℝ}

def rowCoeff (γ T : ℝ) := 8*shockCoeff γ*(2*T/(stateMatrix γ (reference γ) 0 0))

set_option maxHeartbeats 520000 in
theorem credit_rows (hg : 1 < γ) (hc : IsCutProfile H₀)
    (cal : Calibrated γ (stateMatrix γ (reference γ) 0 0) η a T)
    (hv : V ∈ Icc (0:ℝ) (1/4))
    (g : Fixed γ V F H₀ φ r S y J M D)
    (e : Slice γ V (stateMatrix γ (reference γ) 0 0) η F t)
    (ht : t ∈ Ico 0 H) (he : ∀ j, y (r j) = meshCenter N j)
    (hs : SharedSpeed F.a H₀ (meshWidth 0 N))
    (hB : ∀ l, 0 ≤ B l) (hU : ∀ l, 0 ≤ U l)
    (hR : ∀ j, 0 ≤ R j)
    (hcontact : ∀ j, gridFactor hm z P (y j) t * F.k.m j t ≤ R j)
    (hd : 0 ≤ δ) (hbad : ∀ j, (bad j).card ≤ m)
    (hpay : ∀ l u, |F.a.X l t-u| ≤ 2*meshWidth 0 N → ∀ j,
      grouped F.a H₀ (meshWidth 0 N) t j l → missed B bad δ F.a (gridFactor hm z P u t) t l j)
    (hflag : ∀ l i, D l i = 1 → ∀ u, |F.a.X l t-u| ≤ 2*meshWidth 0 N →
      |F.d.X i t-u| ≤ 2*meshWidth 0 N → gridFactor hm z P u t * F.a.m l t ≤ U l)
    (x : ℝ) :
    let A := (∑ l, B l) + (m:ℝ)^8*m*δ
    (∑ j, gridFactor hm z P (y j) t * |(F.P t x).rate (lk j)|) ≤
      rowCoeff γ T*(V*A)*((∑ l, F.a.labelDensity t x l)*(∑ i, F.d.labelDensity t x i)) +
      rowCoeff γ T*V^2*((∑ l, (constBand F.a U hU).labelDensity t x l)*(∑ i, F.d.labelDensity t x i)) +
      36*T*((∑ j, (constBand F.k R hR).labelDensity t x j)*(∑ l, F.a.labelDensity t x l)) +
      36*T*((∑ j, (constBand F.k R hR).labelDensity t x j)*(∑ i, F.d.labelDensity t x i)) := by
  intro A
  let d := meshData γ F H₀ r M g.mesh D (t,x)
  let W := fun j => gridFactor hm z P (y j) t
  have hW (j) : 0 ≤ W j := (theta_weight (Y := P t) hm z (y j)).1
  have hA : 0 ≤ A := add_nonneg (Finset.sum_nonneg fun l _ => hB l) (by positivity)
  have hT := cal.2.2.2.1
  have ht' := Ico_subset_Icc_self ht
  have hf := g.fine.trans (min_le_left _ _)
  have hmask := (solved (r := r) (M := M) (hN := g.mesh) (z := (t,x)) hg hc cal g.flag ht e hf).2.2.1
  have hr := calculated_rows (x := x) (r := r) (M := M) (hN := g.mesh) hg hc cal g.flag ht e hf
  have hnear {l i} (hn : d.book.yad l i ≠ 0) :=
    credit_near ht' g.plan he hr hmask hn
  rw [show (F.P t x).rate = d.book.jointRate from g.representative (t,x)]
  refine credit_point (W := W) (B := (constBand F.a U hU).labelDensity t x)
    (R := (constBand F.k R hR).labelDensity t x) hr cal.1 hT.le (F.a.density_pos ht' x)
    (F.d.density_pos ht' x) (F.k.density_pos ht' x) hW ?_ ?_
  · intro j
    change W j * (F.k.m j t*F.k.φ j (x-F.k.X j t)) ≤ R j*F.k.φ j (x-F.k.X j t)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcontact j) (F.k.nonneg _ _)
  intro l i
  refine le_trans (weighted_ad g.plan.small.1 hg hc hT ht' hv e.mass g.motion e.control hr
    (fun _ k hk => routes_skip (x := x) M g.mesh H₀ F.d.X ht k hk)
    (by intro k j; simp only [meshData]; split <;> simp) l i (hW d.book.dest) hA (hU l)
    (fun hn => credit_group hc g.plan.small.1 ht' hs hB hd hbad hpay (hnear hn).1)
    (fun hn h => hflag l i h _ (by linarith only [(hnear hn).1,g.plan.small.1]) (hnear hn).2)) ?_
  simp only [constBand,TrialBand.labelDensity,rowCoeff]
  exact le_of_eq (by ring)

end Glass.Reverse12.Weighted.RateMap
