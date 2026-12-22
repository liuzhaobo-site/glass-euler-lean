import Next.SlabBalance
import Next.SlabTelescope

open Set MeasureTheory
namespace Glass

def SlabTrial (γ L T δ A B S : ℝ) (K : Set (ℝ × ℝ × ℝ)) (U : Path) : Prop :=
  0 ≤ δ ∧ ∃ (N : ℕ) (t : ℕ → ℝ), MonotoneOn t (Iic N) ∧ t 0 = 0 ∧ t N = T ∧
    ∀ k < N, ∃ b : SlabData, SlabMatch γ L (t k) (t (k+1)) U b ∧
      (∀ i : Fin b.m, (b.f i).OnRow γ δ S K (b.p i.val) (b.p (i.val+1)) (b.s i)) ∧
      (∑ i, (b.f i).physicalMass) ≤ A ∧ (∑ i, (b.f i).extra) ≤ B

theorem slab_weak {γ L T : ℝ} (hg : 1 < γ) {E Q : State → ℝ} (h : EntropyPair γ E Q)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) {S : ℝ} (hS : 0 ≤ S) {φ : Test}
    (hφ : IsTest L T φ) (hp : ∀ z, 0 ≤ φ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ A B : ℝ} {U : Path}, SlabTrial γ L T δ A B S K U →
      IntegrableOn (weakFn U E Q φ) (strip L T) →
      -(C * (δ*A+B) * T) ≤ weak L T U E Q φ := by
  obtain ⟨C,hC,hb⟩ := slab_loss hg h hK hS hφ hp
  refine ⟨C,hC,?_⟩
  rintro δ A B U ⟨hd,N,t,ht,h₀,hT,hm⟩ hi
  have hz (s : ℝ) (hs : s ∉ Ioo 0 T) : sectionValue L U E φ s = 0 := by
    have h0 (x : ℝ) : φ (s,x) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hx => hs (hφ.2.2 hx).1)
    simp [sectionValue,h0]
  refine slab_telescope hi N t ht h₀ hT (sectionValue L U E φ) (C*(δ*A+B))
    (hz _ (by simp)) (hz _ (by simp)) ?_
  intro k hk
  obtain ⟨b,hm',hf,ha,he⟩ := hm k hk
  have ho := ht (show k ∈ Iic N from hk.le)
    (show k+1 ∈ Iic N from hk) (Nat.le_succ k)
  have hr : Icc (t k) (t (k+1)) ⊆ Icc (0:ℝ) T := by
    rw [← h₀, ← hT]
    exact Icc_subset_Icc (ht (Nat.zero_le _) hk.le (Nat.zero_le _))
      (ht hk (Nat.le_refl _) hk)
  rw [slab_balance hφ hr ho hi hm']
  exact sub_le_sub_left (hb (fun i : Fin b.m => b.p i.val) (fun i => b.p (i.val+1))
    b.f b.s b.a ho hd hf ha he) _

end Glass
