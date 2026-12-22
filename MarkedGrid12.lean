import BackFixed12
import BoxLayout12
import UniformTrial12

noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted.RateMap
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V W T K t x δ b σ : ℝ} {L N n m : ℕ} {F : MeshRun (Fin L) κ ν N n H}
    {S : Finset κ} {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y : ν → ℝ}
    {J : Finset (Fin L)} {M : Schedule H N S J}
    {D : Fin L → κ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {weights : Fin (10*N) → ℝ}

def Marked (F : MeshRun (Fin L) κ ν N n H) (J : Finset (Fin L)) (S : Finset κ)
    (D : Fin L → κ → ℝ) (m : ℕ) (z : ℕ → ℝ) (P : ℝ → ℕ → ℝ)
    (weights : Fin (10*N) → ℝ) (b σ : ℝ) :=
  ∀ v, ∀ j : ℕ, 1 ≤ j → j ≤ m → ∃ l ∉ J, ∃ i ∈ S, D l i = 1 ∧
    (∀ t, F.d.X i t = P t j) ∧ F.d.X i 0 = H/2+32*z j ∧
    (∃ s ∈ Icc 0 H, F.a.X l s = meshCenter N v ∧ F.d.X i s = meshCenter N v) ∧
    F.a.m l 0 = targetMass b σ (∑ r, weights r) (weights v) (meshCenter N v) z j ∧
    F.d.m i 0 = b/(j:ℝ)^2

open Rank Layout

variable (A : Fin L ≃ (Fin m × Tags N) ⊕ LaunchSlot H N)
  (D₀ : κ ≃ Fin m ⊕ LaunchSlot H N) (perm : Equiv.Perm (Fin L))

def principalIndex (hm : 0 < m) (D₀ : κ ≃ Fin m ⊕ LaunchSlot H N) (j : ℕ) : κ :=
  D₀.symm (.inl ⟨min (j-1) (m-1),by omega⟩)

omit [Fintype κ] in
theorem principalIndex_eq (hm : 0 < m) (j : Fin m) :
    principalIndex hm D₀ (j.val+1) = D₀.symm (.inl j) := by
  unfold principalIndex
  congr 2
  exact Fin.ext (by simp only [Nat.add_sub_cancel,min_eq_left (by omega : j.val ≤ m-1)])

omit [Fintype ν] in
theorem routed_seed (_hm : 0 < m) (hN : 0 < N) (hb : 0 < b) (hs : 0 < σ)
    (hw : ∀ i, 0 ≤ weights i) (hz : Glass.Reverse12.Schedule z)
    (shape : Shapes F.a F.d F.k y φ (meshWidth 0 N))
    (hp : ∀ j : Fin m, ∀ t, F.d.X (D₀.symm (.inl j)) t = P t (j.val+1))
    (h₀ : ∀ j : Fin m, F.d.X (D₀.symm (.inl j)) 0 = H/2+32*z (j.val+1))
    (h₁ : ∀ j : Fin m, F.d.m (D₀.symm (.inl j)) 0 = b/((j.val:ℝ)+1)^2)
    (h₂ : ∀ q : Fin m × Tags N, F.a.m (perm.symm (A.symm (.inl q))) 0 =
      targetMass b σ (∑ i, weights i) (weights q.2) (meshCenter N q.2) z (q.1.val+1))
    (h₃ : ∀ q : Fin m × Tags N, ∃ t ∈ Icc 0 H,
      F.a.X (perm.symm (A.symm (.inl q))) t = meshCenter N q.2 ∧
      F.d.X (D₀.symm (.inl q.1)) t = meshCenter N q.2) :
    Marked F (labels (second A) perm) (first D₀) (designated A D₀ ∘ perm) m z P weights b σ ∧
    Routed F (labels (second A) perm) (first D₀) m P ∧
    (∑ l ∈ (labels (second A) perm)ᶜ, F.a.m l 0) ≤ 2*4^8*(σ*b^3) := by
  have pick (l) (hl : l ∉ labels (second A) perm) :
      ∃ q : Fin m × Tags N, perm.symm (A.symm (.inl q)) = l := by
    cases h : A (perm l) with
    | inl q => exact ⟨q,perm.symm_apply_eq.mpr (A.symm_apply_eq.mpr h.symm)⟩
    | inr j => exact False.elim (hl (by simp [labels,second_iff,h]; exact ⟨j.1,j.2,rfl⟩))
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro v j hj hj'
    let k : Fin m := ⟨j-1,by omega⟩
    have hj₀ : j = k.val+1 := by change j = (j-1)+1; omega
    rw [hj₀]
    refine ⟨perm.symm (A.symm (.inl (k,v))),by simp [labels,second_iff],
      D₀.symm (.inl k),by simp [first_iff],?_,hp k,h₀ k,h₃ (k,v),h₂ (k,v),?_⟩
    · rw [Function.comp_apply,perm.apply_symm_apply]
      exact designated_at A D₀ (k,v)
    simpa only [Nat.cast_add,Nat.cast_one] using h₁ k
  · intro l hl
    obtain ⟨q,rfl⟩ := pick l hl
    obtain ⟨s,hst,hx,hy⟩ := h₃ q
    refine ⟨q.1.val+1,by omega,by omega,q.2,?_⟩
    intro t ht he
    have h' := (hp q.1 t).trans he
    have yr := (shape.right (D₀.symm (.inl q.1))).1
    have e : s = t := by
      rcases le_total s t with h|h
      · linarith only [hy,h',h,(acoustic_secants (F.d.lip _) yr hst ht h).2]
      linarith only [hy,h',h,(acoustic_secants (F.d.lip _) yr ht hst h).2]
    rwa [← e]
  · intro i hi
    obtain ⟨j,hj⟩ := (first_iff D₀ i).mp hi
    refine ⟨j.val+1,by omega,by omega,fun t _ => ?_⟩
    rw [← D₀.symm_apply_eq.mpr hj.symm]
    exact hp j t
  refine le_trans ?_ (Seeds.left_budget A hw hb hs hz hN)
  rw [← Equiv.sum_comp perm (Seeds.left A b σ z weights)]
  refine (le_of_eq (Finset.sum_congr rfl ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_)
  · intro l hl
    obtain ⟨q,rfl⟩ := pick l (Finset.mem_compl.mp hl)
    simpa only [Seeds.left,perm.apply_symm_apply,A.apply_symm_apply,Sum.elim_inl] using h₂ q
  intro l _ hl
  obtain ⟨j,hj⟩ := (second_iff A (perm l)).mp
    (Finset.mem_filter.mp (by simpa using hl : l ∈ labels (second A) perm)).2
  simp [Seeds.left,hj]

end Glass.Reverse12.Weighted.RateMap
