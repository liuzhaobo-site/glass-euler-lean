import FreeJoint12
import UniformTrial12
import Update12

noncomputable section
open Set MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x B : ℝ} {L N n : ℕ} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ}




namespace RateMap
open LeafTable Metric
open scoped NNReal


variable {a b δ : ℝ}


variable {X : Type} [TopologicalSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {ι : Type} {i : SpeedBand}
    



variable {ρ d C K D : ℝ} {u : X → ℝ → SliceState L κ ν}
    {Y : ν → ℝ} {Z₀ : X → Fin L → ℝ}



open Rank Seeds



theorem Seeds.continuous {σ : ℝ} (hb : 0 < b) (hs : 0 < σ)
    (A : Fin L ≃ (Fin n × Tags N) ⊕ LaunchSlot H N)
    (D : κ ≃ Fin n ⊕ LaunchSlot H N) (z : ℕ → ℝ)
    {W : X → Tags N → ℝ} (hW : Continuous W) (hn : ∀ v i, 0 ≤ W v i)
    (e : Labels (Fin L) κ (Tags N)) :
    Continuous (fun v => initial A D b σ z (W v) e) := by
  rcases e with ((l|i)|k)
  · simp only [initial,Sum.elim_inl,left]
    cases A l with
    | inr s => exact continuous_const
    | inl p =>
      simp only [Sum.elim_inl,targetMass]
      apply Continuous.div
      · exact continuous_const.mul ((continuous_apply p.2).comp hW)
      · exact continuous_const.mul (continuous_const.add
          (continuous_finsetSum _ fun i _ => (continuous_apply i).comp hW))
      intro v
      have h : 0 ≤ ∑ i, W v i := Finset.sum_nonneg fun i _ => hn v i
      positivity
  · exact continuous_const
  · exact continuous_const

theorem advance_right {f : ℝ → ℝ} {P : C(Window H,ℝ)} {y τ : ℝ}
    (hy : |y| ≤ 3/4 * H) (ht : τ ∈ Icc 0 H)
    (hm : Measurable f) (hf : ∀ s, |f s - 1| ≤ 1/4)
    (he : ∀ t : Window H, P t = y + ∫ s in τ..(t:ℝ), f s) :
    P ∈ pathBand H := by
  have hh (s : ℝ) : |f s| ≤ 3/2 := by
    obtain ⟨a,b⟩ := abs_le.mp (hf s)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hi (s t) := primitive_integrable (f := fun _ : Unit => f)
    (fun _ => hm) (fun _ => hh) () s t
  have h (s t : Window H) (hst : (s:ℝ) ≤ t) :
      P t - P s ∈ Icc (3/4*((t:ℝ)-s)) (5/4*((t:ℝ)-s)) := by
    rw [he,he,add_sub_add_left_eq_sub,intervalIntegral.integral_interval_sub_left
      (hi τ t) (hi τ s)]
    constructor
    · have h := intervalIntegral.integral_mono_on hst (intervalIntegrable_const (c := (3/4:ℝ)))
        (hi s t) (fun x _ => by linarith [(abs_le.mp (hf x)).1])
      rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at h
    have h := intervalIntegral.integral_mono_on hst (hi s t)
      (intervalIntegrable_const (c := (5/4:ℝ))) (fun x _ => by linarith [(abs_le.mp (hf x)).2])
    rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at h
  refine ⟨fun t => ?_,h⟩
  have hτ : P ⟨τ,ht⟩ = y := by rw [he]; simp
  have hy' := abs_le.mp hy
  rcases le_total τ (t:ℝ) with hle | hle
  · have hh := h ⟨τ,ht⟩ t hle
    rw [hτ] at hh
    simp only at hh
    constructor <;> linarith [hh.1,hh.2,ht.1,t.property.2]
  have hh := h t ⟨τ,ht⟩ hle
  rw [hτ] at hh
  simp only at hh
  constructor <;> linarith [hh.1,hh.2,ht.2,t.property.1]

theorem advance_left {f : ℝ → ℝ} {P : C(Window H,ℝ)} {y τ : ℝ}
    (hy : |y| ≤ 3/4 * H) (ht : τ ∈ Icc 0 H)
    (hm : Measurable f) (hf : ∀ s, |f s + 1| ≤ 1/4)
    (he : ∀ t : Window H, P t = y + ∫ s in τ..(t:ℝ), f s) :
    -P ∈ pathBand H := by
  refine advance_right (f := fun s => -f s) (y := -y) (by simpa using hy) ht
    hm.neg (fun s => ?_) (fun t => ?_)
  · rw [show -f s - 1 = -(f s+1) by ring,abs_neg]
    exact hf s
  rw [ContinuousMap.neg_apply,he,intervalIntegral.integral_neg,neg_add]

theorem Domain.freeQuarter (g : Domain γ ρ d u)
    (hr : SpeedRange γ ρ d C K D) (hg : 1 < γ)
    (hq : D * (K * (C*d + ρ) + d + d) ≤ 1/4)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Z₀ : X → Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ) (v : X) :
    let f := freeSpeed γ H₀ φ w Z₀ Y S τ u v
    (∀ e, Measurable (fun s => f s e)) ∧
    (∀ l s, |f s (la l) - 1| ≤ 1/4) ∧ ∀ i s, |f s (ld i) + 1| ≤ 1/4 := by
  let σ := Tuple.sort (Z₀ v)
  have h := Rank.domain γ u g σ
  have he (s : ℝ) := quarter_velocity hr hg hq hc hφ hw (starts Z₀ σ v)
    Y S s (branch u σ v s) (h.small v s) (h.anchor v s) τ (pattern H₀ w (starts Z₀ σ v) s)
  exact ⟨fun e => h.measurable hr hg hc hφ hw (starts Z₀ σ) Y S τ v
    ((swapLabel κ ν σ).symm e),fun l s => (he s).1 (σ.symm l),fun i s => (he s).2 i⟩



variable {A₀ : ℝ≥0} {J : Finset (Fin L)} {u : X → ℝ → SliceState L κ (Tags N)}

/-- Leave room for payer labels, which can already have mass at 0. -/
theorem reserve_constants (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ρ d C K D V δ a R W F ε : ℝ,
      Constants γ ρ d C K D V δ a R ∧ D * (K * (C*d + ρ) + d + d) ≤ 1/4 ∧
      0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, MeanBounds γ ρ d H (8*b) W F ∧
      24 * spendCoeff (baseH γ) R * (4*b)^2 ≤ b ∧
      ∀ σ ∈ Icc (0:ℝ) 1, 4^8 * σ * b^2 ≤ 1/2 := by
  obtain ⟨ρ,d,C,K,D,V,δ,a,R,W,F,ε,g,hq,hε,h⟩ := box_constants hg hH
  refine ⟨ρ,d,C,K,D,V,δ,a,R,W,F,ε/4,g,hq,by positivity,?_⟩
  intro b hb
  have hb₀ := hb.1
  obtain ⟨_,hc,hs⟩ := h (4*b) ⟨by positivity,by linarith [hb.2]⟩
  exact ⟨(h b ⟨hb₀,by linarith [hb.2]⟩).1,by linarith only [hc],
    fun σ hσ => by linarith only [hs σ hσ]⟩

theorem Seeds.three (A : Fin L ≃ (Fin n × Tags N) ⊕ LaunchSlot H N)
    (D : κ ≃ Fin n ⊕ LaunchSlot H N) {z : ℕ → ℝ} {σ : ℝ}
    {W : Tags N → ℝ} (hW : ∀ i, 0 ≤ W i)
    (hb : 0 < b) (hs : 0 < σ) (hz : Glass.Reverse12.Schedule z) (hN : 0 < N)
    (hsmall : 4^8 * σ * b^2 ≤ 1/2) :
    (∀ e, 0 ≤ initial A D b σ z W e) ∧ ∑ e, initial A D b σ z W e ≤ 3*b := by
  refine ⟨(budget A D hW hb hs hz hN (hsmall.trans (by norm_num))).1,?_⟩
  simp only [initial,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero]
  exact (add_le_add (left_budget A hW hb hs hz hN) (right_budget D hb)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hsmall hb.le])

theorem Inputs.reserve [CompactSpace X] (g : Inputs γ ρ d H u A₀)
    (hr : Constants γ ρ d C K D V δ a b)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hH : 0 < H) (M : Schedule H N S J) (hN : 0 < N) (flags : Fin L → κ → ℝ)
    (hd : ∀ l i, flags l i = 0 ∨ flags l i = 1)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (v : X) (ht : t ∈ Icc (0:ℝ) H)
    (htotal : (∑ e, runningMass (fun s => max ((u v s).2.1 e) 0) H) ≤ 2*T)
    (initial : Labels (Fin L) κ (Tags N) → X → ℝ) (hi : ∀ e, 0 ≤ initial e v)
    (hseed : (∑ e, initial e v) ≤ 3*T/4)
    (hcost : 24 * spendCoeff (baseH γ) b * T^2 ≤ T/4)
    (back : Labels (Fin L) κ (Tags N) → Bool) :
    (∑ e, runningMass (clipped H (back e) (initial e)
      (fun y => charge γ H₀ φ M hN flags u e (Tuple.sort (initialCenters u y)) y) v) t) ≤
      T := by
  let σ := Tuple.sort (initialCenters u v)
  let π := swapLabel κ (Tags N) σ
  let hw := mesh_width_pos 0 hN
  let book := fun (_ : X) (_ _ : ℝ) => Classical.choice (storage M hH hN)
  let G := (g.reindex σ).run H₀ hφ hw (meshCenter N) S M.d.time book 0
  have hrun : (∑ e, runningMass (fun s => max ((branch u σ v s).2.1 e) 0) H) ≤ 2*T :=
    (Equiv.sum_comp π (fun e => runningMass (fun s => max ((u v s).2.1 e) 0) H)).trans_le htotal
  have hB : bandsMass (G v).a (G v).d (G v).k H ≤ 2*T := by
    simp only [Fintype.sum_sum_type] at hrun
    exact hrun
  have hdata := (g.reindex σ).trial H₀ hφ hw (meshCenter N) S M.d.time book hr hg hc 0
  have h := hdata.update_mass (D := flags ∘ σ) hg hc hr.calibrated
    (fun l i => hd (σ l) i) hf (Equiv.refl _) (ranked M σ) hN v ht hB
    (initial ∘ π) (fun e => hi (π e)) (back ∘ π)
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · symm
    refine Fintype.sum_equiv π _ _ fun e => ?_
    have he (z : ℝ × ℝ) := g.rank_run H₀ hφ hw M hN flags book 0 σ v z
    dsimp only at he
    have he' : (swapLabel κ (Tags N) (Tuple.sort (initialCenters u v))).symm (π e) = e :=
      π.symm_apply_apply e
    apply congrArg (fun f => runningMass f t)
    funext s
    simp only [he,clipped,Function.comp_apply,charge,he',σ]
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp π (fun e => initial e v)]
    exact (add_le_add hseed hcost).trans_eq (by ring)

end RateMap
end Glass.Reverse12.Weighted

