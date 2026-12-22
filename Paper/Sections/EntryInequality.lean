import Paper.Sections.EntryShare
import Paper.Sections.EntryNorm

/-! §9.1. Absorb only the feedback of positive generations.
The zeroth-generation bound follows directly from the initial slot. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν] {H₀ φ : ℝ → ℝ}

def EntryInequality (A c b : ℝ) (F : MeshRun (Fin L) κ ν N n H)
    (H₀ : ℝ → ℝ) (S : Finset κ) [Nonempty (↥S)] : Prop :=
  ∀ j : Fin (n+1), 0 < j.val →
    let B := √(entrySquare (fun k : S => F.d.X k) F.a H₀ (meshWidth 0 N) j.val)
    let M := generationMass c b j.val
    let V := bandsMass F.a F.d F.k 0
    ∃ e : ℝ, e ≤ A*M ∧ B ≤ A*M+A*V^3*B^2+e

theorem share_of_entry (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (A : ℝ) (_hA : 0 < A) :
    ∃ ε G : ℝ, 0 < ε ∧ 0 < G ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {w : ℕ → Fin (10*N) → ℝ}
      {S : Finset κ} [Nonempty (↥S)],
      0 < N → F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → RealCosts F H₀ φ i w → SharedSpeed F.a H₀ (meshWidth 0 N) →
      PrincipalTable F i S →
      EntryInequality A c b F H₀ S → ShareBound G c b F w := by
  let K := max 1 A
  have hK : 0 < K := one_pos.trans_le (le_max_left _ _)
  have hK' : 1 ≤ K := le_max_left _ _
  have hK₀ : (9:ℝ) ≤ 16*K^3 := by
    have hp := pow_le_pow_left₀ zero_le_one hK' 3
    norm_num at hp
    linarith
  obtain ⟨ε,G,hε,hG,hg'⟩ := entry_share hg hH hc hφ (16*K^3) (by positivity)
  have h₀ : 0 ≤ H := by linarith
  obtain ⟨δ,hδ,hv⟩ := entry_square_volume hg h₀
  have hlim : Continuous (fun x : ℝ => 4*K*(11*x)^4) := by fun_prop
  obtain ⟨η,hη,hη'⟩ := nhds_basis_closedBall.mem_iff.mp
    (hlim.continuousAt (x := 0) (gt_mem_nhds (by norm_num : (4*K*(11*0)^4) < 1)))
  refine ⟨min ε (min δ (min 1 η)),G,by positivity,hG,?_⟩
  intro b hb c hc' κ ν _ _ L N n J tag F W z r i y O w S _ hN hval ha hi hw hs hp hfeed
  obtain ⟨hε',h'⟩ := le_min_iff.mp hb.2
  obtain ⟨hδ',h''⟩ := le_min_iff.mp h'
  obtain ⟨hb₁,hbη⟩ := le_min_iff.mp h''
  apply hg' b ⟨hb.1,hε'⟩ c hc' hN hval ha hi hw hs hp
  intro j
  let D := fun k : S => F.d.X k.val
  have hω := mesh_width_pos 0 hN
  rcases Nat.eq_zero_or_pos j.val with hj|hj
  · rw [hj]
    exact (entry_square_zero h₀ hc hω hb.1.le hval.init D).trans
      ((show (3*generationMass c b 0)^2 = 9*(generationMass c b 0)^2 by ring).trans_le
        (mul_le_mul_of_nonneg_right hK₀ (sq_nonneg _)))
  let V := bandsMass F.a F.d F.k 0
  let E := entrySquare D F.a H₀ (meshWidth 0 N) j.val
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht := left_mem_Icc.mpr h₀
  have hV : 0 ≤ V := add_nonneg (add_nonneg (F.a.nonneg_total ht) (F.d.nonneg_total ht))
    (F.k.nonneg_total ht)
  have hV' : V ≤ 11*b := by
    have hv' := (hval.init.bounds ⟨hb.1.le,hb₁⟩ hc'.2).2
    norm_num at hv'
    exact hv'
  have hsmall : 4*K*V^4 ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV hV' 4)
      (by positivity : 0 ≤ 4*K)).trans
    exact le_of_lt (hη' (show b ∈ closedBall (0:ℝ) η by
      rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_pos hb.1]
      exact hbη))
  have hv' : E ≤ (2*V)^2 := hv b ⟨hb.1,hδ'⟩ c hc' (D := D)
    (K := fun k : S => F.d.A k) hval hc hω (fun k => F.d.lip k)
    (fun k => (ha.mesh.right k).1) j.val
  have hbv : √E ≤ 2*V := sqrt_le_iff.mpr ⟨by positivity,hv'⟩
  obtain ⟨e,he,hbe⟩ := hfeed j hj
  have hM : 0 ≤ generationMass c b j.val := by
    have := hb.1
    unfold generationMass
    positivity
  have hka : A ≤ K := le_max_right _ _
  have hm := mul_le_mul_of_nonneg_right hka hM
  refine share_absorb (sqrt_nonneg E) hK.le hV hsmall hbv (he.trans hm) ?_ ?_
  · exact hbe.trans (add_le_add_left (add_le_add hm
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hka
        (pow_nonneg hV 3)) (sq_nonneg _))) _)
  · rw [sq_sqrt hE]
    exact le_mul_of_one_le_left hE hK'

end Glass
