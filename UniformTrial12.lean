import FreeBook12
import Weight12
import Sampling12
noncomputable section
open Set MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000
set_option Elab.async false

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap
open LeafTable Metric
open scoped NNReal


variable {a b δ : ℝ}


variable {X : Type} [TopologicalSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {ι : Type} {i : SpeedBand}
    {A : X → TrialBand ι i H} {Z : X → ℝ → GasMatrix}



variable {ρ d C K D : ℝ} {u : X → ℝ → SliceState L κ ν}
    {Y : ν → ℝ} {Z₀ : X → Fin L → ℝ}


theorem quarter_constants (hg : 1 < γ) :
    ∃ ρ d C K D V δ a b, Constants γ ρ d C K D V δ a b ∧
      D * (K * (C*d + ρ) + d + d) ≤ 1/4 := by
  obtain ⟨ρ,d,C,K,D,V,δ,a,b,h⟩ := constants_exist hg
  have hD := h.lip_pos
  have hK := h.pos
  have hC := h.bound
  have hr := h.radius
  have hd := h.mass
  let E := D * (K * (C+1) + 2)
  have he : 0 < E := by unfold E; positivity
  let z := min ρ (min d ((1/4)/E))
  have hz : 0 < z := by unfold z; positivity
  have hz₁ : z ≤ ρ := min_le_left _ _
  have hz₂ : z ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hz₃ : z*E ≤ 1/4 := (le_div_iff₀ he).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨z,z,C,K,D,V,δ,a,b,
    ⟨h.toSpeedRange.shrink ⟨hz,hz₁⟩ ⟨hz,hz₂⟩,h.calibrated,hz₂.trans h.size,
      hz₂.trans h.margin,?_⟩,?_⟩
  · exact fun U hu hn => h.controls U hu fun x => (hn x).trans
      (add_le_add (mul_le_mul_of_nonneg_left hz₂ hC.le) hz₁)
  · exact le_trans (le_of_eq (show D * (K * (C*z+z)+z+z) = z*E by unfold E; ring)) hz₃

theorem quarter_speed (h : SpeedRange γ ρ d C K D) (hg : 1 < γ)
    (hq : D * (K * (C*d + ρ) + d + d) ≤ 1/4)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ) (v : SliceState L κ ν)
    (hv : positiveTotal v.2.1 ≤ d) (hm : v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) ρ)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (x m e : ℝ) (ha : |m| ≤ d) (he : |e| ≤ d) :
    |sliceSpeed γ H₀ φ w Z Y S t v σ x m e - σ| ≤ 1/4 := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨_,hn⟩ := h.physical_near hp hc hφ hw Z Y S t v hv hm x
  have hd := h.mass
  have hρ := h.radius
  have hC := h.bound
  have hK := h.pos
  have hz : ‖reference γ - reference γ‖ ≤ K * (C*d + ρ) := by
    rw [sub_self,norm_zero]
    positivity
  have h₀ : |(0:ℝ)| ≤ d := by simpa using hd.le
  have h₁ := h.lip σ hs _ _ m 0 e 0 hn hz ha h₀ he h₀
  have h₂ : acousticVelocity γ σ (reference γ) 0 0 = σ := by
    simp [acousticVelocity_eq,acousticC_reference hg]
  rw [h₂,sub_zero,sub_zero] at h₁
  exact h₁.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add hn ha) he)
    h.lip_pos.le).trans hq)

theorem quarter_velocity (h : SpeedRange γ ρ d C K D) (hg : 1 < γ)
    (hq : D * (K * (C*d + ρ) + d + d) ≤ 1/4)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ) (v : SliceState L κ ν)
    (hv : positiveTotal v.2.1 ≤ d) (hm : v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) ρ)
    (τ : κ → ℝ) (P : CutPattern L) :
    (∀ l, |leftVelocity γ H₀ φ w Z Y S P t v l - 1| ≤ 1/4) ∧
    ∀ i, |rightVelocity γ H₀ φ w Z Y S τ t t v i + 1| ≤ 1/4 := by
  have hs := quarter_speed h hg hq hc hφ hw Z Y S t v hv hm
  have hz : |(0:ℝ)| ≤ d := by simpa using h.mass.le
  constructor
  · intro l
    exact hs 1 (Or.inr rfl) _ _ _ ((blockMass_le_total P v l).trans hv)
      ((slice_correction_bound hg hc hφ hw Z Y S t v _).trans hv)
  intro i
  rw [← sub_neg_eq_add,rightVelocity]
  split
  · exact hs (-1) (Or.inl rfl) _ _ _
      (by rw [abs_of_nonneg (le_max_right _ _)]; exact (balance_le_total _ _).trans hv) hz
  split
  · norm_num
  exact hs (-1) (Or.inl rfl) _ _ _ hz hz



/-- All constants precede the mesh. At V=4b the mass box has radius 8b.
The same smallness threshold controls the Picard bound, the speed band,
the prescribed seed and the full row expenditure. -/
theorem box_constants (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ρ d C K D V δ a R W F ε : ℝ,
      Constants γ ρ d C K D V δ a R ∧ D * (K * (C*d + ρ) + d + d) ≤ 1/4 ∧
      0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, MeanBounds γ ρ d H (8*b) W F ∧
      24 * spendCoeff (baseH γ) R * (4*b)^2 ≤ 4*b ∧
      ∀ σ ∈ Icc (0:ℝ) 1, 4^8 * σ * b^2 ≤ 1 := by
  obtain ⟨ρ,d,C,K,D,V,δ,a,R,g,hq⟩ := quarter_constants hg
  obtain ⟨B,W,F,m⟩ := mean_bounds g.toSpeedRange hg hH
  have hR := g.calibrated.2.2.2.1
  have h₀ := g.calibrated.1
  have hp : 0 < spendCoeff (baseH γ) R := by unfold spendCoeff; positivity
  have hB := m.small.1
  refine ⟨ρ,d,C,K,D,V,δ,a,R,W,F,min (B/8) (min (1/(96*spendCoeff (baseH γ) R)) (1/256)),
    g,hq,by positivity,?_⟩
  intro b hb
  have hb₀ := hb.1
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb.2
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  have hb' : 8*b ≤ B := by linarith
  have hh (L : ℝ) (hl : 0 < L) : L*(8*b)*H ≤ L*B*H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' hl.le) hH
  refine ⟨⟨m.size,m.lip,⟨by positivity,hb'.trans m.small.2⟩,(hh W m.size.1).trans m.displacement,
    (hh F m.lip.1).trans m.compression⟩,?_,?_⟩
  · have hc := (le_div_iff₀ (by positivity : 0 < 96*spendCoeff (baseH γ) R)).mp h₃
    linarith only [mul_le_mul_of_nonneg_right hc hb₀.le]
  intro σ hσ
  have hs : b^2 ≤ ((1:ℝ)/256)^2 := pow_le_pow_left₀ hb₀.le h₄ 2
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hσ.2 (by positivity : 0 ≤ (4:ℝ)^8))
    hs (sq_nonneg b) (by positivity)).trans (by norm_num)
namespace Seeds
open Rank
variable {σ : ℝ} {z : ℕ → ℝ}
variable (A : Fin L ≃ (Fin n × Tags N) ⊕ LaunchSlot H N)
    (D : κ ≃ Fin n ⊕ LaunchSlot H N)

def left (b σ : ℝ) (z : ℕ → ℝ) (W : Tags N → ℝ) (l : Fin L) :=
  Sum.elim (fun p : Fin n × Tags N =>
    targetMass b σ (∑ i, W i) (W p.2) (meshCenter N p.2) z (p.1.val+1))
    (fun _ => 0) (A l)

def right (b : ℝ) (i : κ) :=
  Sum.elim (fun j : Fin n => b/((j.val:ℝ)+1)^2) (fun _ => 0) (D i)

def initial (b σ : ℝ) (z : ℕ → ℝ) (W : Tags N → ℝ) : Labels (Fin L) κ (Tags N) → ℝ :=
  Sum.elim (Sum.elim (left A b σ z W) (right D b)) (fun _ => 0)

theorem left_budget {W : Tags N → ℝ} (hW : ∀ i, 0 ≤ W i)
    (hb : 0 < b) (hs : 0 < σ) (hz : Glass.Reverse12.Schedule z) (hN : 0 < N) :
    ∑ l, left A b σ z W l ≤ 2 * 4^8 * (σ*b^3) := by
  have hm : 0 < σ*b^3 := by positivity
  have ht : 0 ≤ ∑ i, W i := Finset.sum_nonneg fun _ _ => hW _
  unfold left
  rw [Equiv.sum_comp A,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero]
  refine le_trans ?_ (sum_caps W hW hm (show (0:ℝ) ≤ 4^8 by positivity) n)
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hy : max (z (i.val+1)-meshCenter N j) 0 ≤ 4 :=
    max_le (by linarith [hz.range_bound (i.val+1) (by omega),(meshCenter_mem hN j).1])
      (by norm_num)
  unfold targetMass cap
  dsimp only
  rw [mul_comm (4^8:ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) hy 8) hm.le) (hW _))
    (by positivity)

theorem right_budget (hb : 0 < b) :
    ∑ i, right D b i ≤ 2*b := by
  unfold right
  rw [Equiv.sum_comp D,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j => b/((j:ℝ)+1)^2)]
  have h := mul_le_mul_of_nonneg_left
    ((inverse_squares n).trans (sub_le_self _ (by positivity))) hb.le
  rw [Finset.mul_sum,mul_comm b 2] at h
  simpa only [← mul_div_assoc,mul_one] using h

theorem budget {W : Tags N → ℝ} (hW : ∀ i, 0 ≤ W i)
    (hb : 0 < b) (hs : 0 < σ) (hz : Glass.Reverse12.Schedule z) (hN : 0 < N)
    (hsmall : 4^8 * σ * b^2 ≤ 1) :
    (∀ e, 0 ≤ initial A D b σ z W e) ∧ ∑ e, initial A D b σ z W e ≤ 4*b := by
  constructor
  · rintro ((l|i)|k)
    · change 0 ≤ left A b σ z W l
      unfold left
      cases A l with
      | inl p =>
        have h := hW p.2
        have ht : 0 ≤ ∑ i, W i := Finset.sum_nonneg fun _ _ => hW _
        simp only [Sum.elim_inl,targetMass]
        positivity
      | inr => exact le_rfl
    · change 0 ≤ right D b i
      unfold right
      cases D i with
      | inl => simp only [Sum.elim_inl]; positivity
      | inr => exact le_rfl
    exact le_rfl
  simp only [initial,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero]
  exact (add_le_add (left_budget A hW hb hs hz hN) (right_budget D hb)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hsmall hb.le])

end Seeds
end RateMap
end Glass.Reverse12.Weighted

