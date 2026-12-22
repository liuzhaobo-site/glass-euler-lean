import Next.EuclidMeans
import Next.ForwardGrid

open Set Real
noncomputable section
namespace Glass.ForwardGrid

variable {γ b c R H C D : ℝ} {n j k : ℕ} {G : ForwardGrid n c b}

def euclid (G : ForwardGrid n c b) (x : trialDomain n (√c*b) G.K) :=
  fun i => acousticPair (G.u x i)

def EuclidReady (G : ForwardGrid n c b) (R : ℝ) (a : G.Input) : Prop :=
  G.Ready R a ∧
    ∀ x, ‖acousticPair (deriv (middleInterp (G.u a.x)) x)‖ ≤ -2*c*b*deriv a.S x

theorem Estimates.euclid_mesh (h : G.Estimates γ C D j)
    (hc : 0 < c) (hb : 0 < b) (hsmall : (‖acousticPair‖*C)*c^3 ≤ 1) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, 0 < k ∧ ∀ x,
      BaseWeights n k c b (meshWeights k c b (meanJumps (G.euclid x))) := by
  obtain ⟨k₀,hk⟩ := mesh_of_trace (E := EuclideanSpace ℝ (Fin 2)) n hc hb hsmall one_pos
  refine ⟨k₀,fun k hk' => ⟨(hk _ hk').1,?_⟩⟩
  intro x
  apply (hk _ hk').2.2.2
  calc
    _ ≤ ∑ i, ‖acousticPair‖ * ‖meanJumps (G.u x) i‖ := by
      apply Finset.sum_le_sum
      intro i _
      unfold euclid meanJumps
      rw [← map_sub]
      exact acousticPair.le_opNorm _
    _ = ‖acousticPair‖ * ∑ i, ‖meanJumps (G.u x) i‖ := (Finset.mul_sum ..).symm
    _ ≤ ‖acousticPair‖ * (C*c^5*b^7) :=
      mul_le_mul_of_nonneg_left (h.2.2.2.2.2.2.1 x) (norm_nonneg _)
    _ = _ := by ring

theorem euclid_match (hg : 1 < γ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {n j k : ℕ} {b c R H C D : ℝ} {G : ForwardGrid n c b}
      {d : ReverseData ((n+1)*k) c b},
      G.Estimates γ C D j → 0 < n → 0 < k → 0 < j →
      0 < b → b ≤ c → c ≤ 1/2 → 0 ≤ R → R ≤ C → 0 ≤ D →
      C*(3+D)*√c < shockCoeff γ / 4 →
      0 ≤ H → R*b ≤ ρ → ReverseConditions γ R H d →
      (∀ x, BaseWeights n k c b (meshWeights k c b (meanJumps (G.euclid x)))) →
      ∃ (a : G.Input) (w : Weights ((n+1)*k) c b) (y : d.domain),
        G.EuclidReady R a ∧ w.val = refinedWeights k c b (meanJumps (G.euclid a.x)) ∧
        d.update (w,y) = y ∧
        ∃ q v : ℝ, SliceEq 1 (d.path (w,y) H) (fun z => gasState γ q v (a.S z)) := by
  obtain ⟨ρ,hρ,hm⟩ := joint_reverse_match hg
  refine ⟨ρ,hρ,?_⟩
  intro n j k b c R H C D G d h hn hk hj hb hbc hc hR hC hD hcut hH hρ' hd hw
  obtain ⟨hK,hv,hne,hu,ho,hmove,_,he⟩ := h
  have heu : Continuous G.euclid := continuous_pi fun i =>
    acousticPair.continuous.comp ((continuous_apply i).comp hu)
  obtain ⟨x,w,y,hx,hw',hy,q,v,S,hS,ha,hL,hU,hvar,hder,hend,_,z,hz⟩ :=
    hm hK hv hne hn hk hj hb hbc hc hR hC hD hcut hH hρ' hd
      G.euclid G.out G.move heu ho hmove hw he
  have h₂ (t : ℝ) : ‖acousticPair (deriv (middleInterp (G.u x)) t)‖ ≤
      -2*c*b*deriv S t := by
    rw [← acousticPair_interp]
    exact hder t
  exact ⟨⟨x,S,z⟩,w,y,⟨⟨hx,hS,ha,hL,hU,hvar,fun t =>
    (acousticPair_le _).trans (h₂ t),hz⟩,h₂⟩,hw',hy,q,v,hend⟩

end Glass.ForwardGrid
