import SpeedMismatch12
import OrientEstimate12
import FrontRate12
import TransverseStrength12

/-! Physical interpretation of the scalar, signed and weighted local
estimates. Every triple refers to one actual side of a crossed front. -/
noncomputable section
open Set Real
namespace Glass.MixedGrid12
open Interaction12

def link (γ : ℝ) (p q : Triple) : Link := ⟨entry q,fanSpeed γ p q,velCoeff γ p q⟩

theorem link_transverse (γ : ℝ) (p q : Triple) (i : Fin 3) :
    ‖transversePart q i‖ ≤ (link γ p q).rest i := by
  refine (transverse_norm i q).trans (le_of_eq ?_)
  unfold transverseStrength Link.rest
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [ite_true,add_zero]
  exact Finset.sum_congr rfl (fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1)

def PairFront (γ δ : ℝ) (K : Set Triple) (d : Bool) (p q p' q' : Triple) (i : Fin 3)
    (α s : ℝ) : Prop :=
  if d then FrontAccuracy γ δ K p i α s ∧ p' = spaceWave γ i α p ∧
          signedFan γ p' q' = signedFan γ p q
  else FrontAccuracy γ δ K (signedFan γ p q) i α s ∧ p' = p ∧
          signedFan γ p' q' = spaceWave γ i α (signedFan γ p q)

variable {γ δ s α C A g : ℝ} {K : Set Triple} {d : Bool} {p q p' q' : Triple} {i : Fin 3}

theorem PairFront.accuracy (h : PairFront γ δ K d p q p' q' i α s) :
    FrontAccuracy γ δ K (anchor γ d p q) i α s := by
  cases d <;> exact h.1

theorem PairFront.variation (h : PairFront γ δ K d p q p' q' i α s)
    (hC : 0 ≤ C)
    (hm : ‖q'-(q-waveSlot i (orient d*α))‖ ≤ C* |α| *(link γ p q).demand (link γ p' q') i δ) :
    (∀ j, j ≠ i → |(link γ p' q').q j - (link γ p q).q j| ≤
      C* |α| *(link γ p q).demand (link γ p' q') i δ) ∧
    |entry q' i-(entry q i-orient d*α)| ≤ C* |α| *(link γ p q).load (link γ p' q') i δ ∧
    (i ≠ 1 → 0 < α → |α| ≤ δ) := by
  have he (j : Fin 3) := (waveComponent_error j _ _).trans hm
  have hs (j : Fin 3) : waveComponent j (q-waveSlot i (orient d*α)) =
      entry q j - (if j = i then orient d*α else 0) := by
    rw [← waveComponent_slot]
    fin_cases j <;> rfl
  constructor
  · intro j hj
    have h₁ := he j
    rw [hs,ite_eq_right hj,sub_zero] at h₁
    exact h₁
  constructor
  · have h₁ := he i
    rw [hs,ite_eq_left rfl] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (Link.demand_le _ _ _ _) (by positivity))
  intro hi ha
  have hc := h.accuracy.2.2.2
  rw [ite_eq_right (not_or.mpr ⟨not_le.mpr ha,hi⟩)] at hc
  rw [abs_of_pos ha]
  exact hc.1

/-- Estimates over one pair of adjacent cells, expressed in the
primitive coordinates. The front may belong to either row. -/
structure Geometry (γ δ : ℝ) (d : Bool) (p q p' q' : Triple) (i : Fin 3)
    (α s C g : ℝ) : Prop where
  scale : 1 ≤ C
  gap : 0 < g
  small : g ≤ 1
  mesh : 0 ≤ δ
  wave : |α| ≤ 1
  margin : C^2* |α| ≤ g
  thin : ‖q‖ ≤ 1
  bound : C*(link γ p q).load (link γ p' q') i δ ≤ 1/2
  coeff : ∀ j, |velCoeff γ p' q' j| ≤ C
  away : i ≠ 1 → 1 ≤ C* |velCoeff γ p' q' i|
  speed : ∀ j, |fanSpeed γ p q j-s| ≤ C ∧ |fanSpeed γ p' q' j-s| ≤ C
  coeff_change : ∀ j, |velCoeff γ p' q' j - velCoeff γ p q j| ≤ C* |α|
  speed_change : ∀ j, |fanSpeed γ p' q' j - fanSpeed γ p q j| ≤ C* |α|
  tilt : |∑ j, (piece γ s p' q' j - piece γ s p q j)| ≤ C* |α| *δ
  sharp : ‖q'-(q-waveSlot i (orient d*α))‖ ≤ C* |α| *(link γ p q).demand (link γ p' q') i δ
  stationary : i = 1 → s = 0
  slope : i ≠ 1 →
    pureCoeff γ i (anchor γ d p q) (orient d*entry q i) α ∈ Icc (2*g) C
  cError : |mismatch γ d i (p,q)| ≤ C*‖transversePart q i‖
  sError : |s - pureSpeed γ i (anchor γ d p q) α| ≤ C*δ
  separation : ∀ j, j ≠ i →
    sideDelta d j (entry q' j) i.castSucc * (fanSpeed γ p q j-s) ≤ -g

variable (e : Geometry γ δ d p q p' q' i α s C g)

include e in
theorem Geometry.oriented (hg : 1 < γ) (hi : i ≠ 1) :
    let E := δ+(link γ p q).rest i
    g* |entry q' i| -3*C^2*E ≤ orient d*sgn (entry q' i)*(fanSpeed γ p q i-s) ∧
    |fanSpeed γ p q i-s| ≤ 3*C^2*(|entry q' i| +E) := by
  have hC := zero_le_one.trans e.scale
  have h₁ := (link γ p q).rest_nonneg i
  have h₂ := add_nonneg e.mesh h₁
  have h₃ := e.cError.trans (mul_le_mul_of_nonneg_left
    ((link_transverse γ p q i).trans (le_add_of_nonneg_left e.mesh)) hC)
  have h₄ := e.sError.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₁) hC)
  have hq := (waveComponent_error i _ _).trans e.sharp
  have hm : waveComponent i (q-waveSlot i (orient d*α)) = entry q i-orient d*α := by
    have hx : waveComponent i (q-waveSlot i (orient d*α)) =
        entry q i-waveComponent i (waveSlot i (orient d*α)) := by fin_cases i <;> rfl
    rw [hx,waveComponent_slot,ite_eq_left rfl]
  rw [hm] at hq
  have hb := hq.trans (mul_le_mul_of_nonneg_left (Link.demand_le _ _ _ _) (by positivity))
  exact orient_estimate (d := d) (c := fanSpeed γ p q i)
    (c' := pureSpeed γ i (anchor γ d p q) (orient d*entry q i)) e.scale e.gap.le e.small h₂ (e.slope hi).1 (e.slope hi).2
    e.wave e.margin ((entry_le q i).trans e.thin) h₃ h₄ (pureSpeed_slope hg hi _ _ _) hb

include e in
theorem Geometry.crossing (hg : 1 < γ) (h : PairFront γ δ K d p q p' q' i α s) :
    Link.Crossing (link γ p q) (link γ p' q') d i s (3*C^2) α δ g := by
  have h₁ := e.scale
  have hC := zero_le_one.trans h₁
  have hD : C ≤ 3*C^2 := by nlinarith
  have h₀ := mul_le_mul_of_nonneg_right hD (abs_nonneg α)
  have hE := add_nonneg e.mesh ((link γ p q).rest_nonneg i)
  have hQ := hE.trans ((link γ p q).demand_lower (link γ p' q') i δ)
  obtain ⟨ho,hm,hf⟩ := h.variation hC e.sharp
  have hother := fun j hj => (ho j hj).trans (mul_le_mul_of_nonneg_right h₀ hQ)
  have hM : Link.Motion (link γ p q) (link γ p' q') i s (3*C^2) |α| δ :=
    ⟨h₁.trans hD,abs_nonneg _,e.mesh,fun j => (e.coeff j).trans hD,
     fun hi => (e.away hi).trans (mul_le_mul_of_nonneg_right hD (abs_nonneg _)),
     fun j => ⟨(e.speed j).1.trans hD,(e.speed j).2.trans hD⟩,
     fun j => (e.coeff_change j).trans h₀,fun j => (e.speed_change j).trans h₀,
     fun j hj => (hother j hj).trans
       (mul_le_mul_of_nonneg_left (Link.demand_le _ _ _ _) (by positivity)),
     e.tilt.trans (mul_le_mul_of_nonneg_right h₀ e.mesh)⟩
  refine ⟨hM,e.gap,e.small,(entry_le q i).trans e.thin,?_,hf,?_,
    fun hi => (e.oriented hg hi).1,fun hi => (e.oriented hg hi).2,hother,e.separation⟩
  · intro hi
    exact ⟨by simp [link,fanSpeed,signedSpeed,hi],by simp [link,fanSpeed,signedSpeed,hi],e.stationary hi⟩
  intro _
  exact hm.trans (by linarith only [mul_le_mul_of_nonneg_right e.bound (abs_nonneg α)])

end Glass.MixedGrid12

