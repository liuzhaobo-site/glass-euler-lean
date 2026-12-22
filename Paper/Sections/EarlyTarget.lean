import Paper.Sections.EntryCost
import Paper.Sections.GroupGeometry

/-! §9, after (9.3). Earlier targets meeting the same principal wave in
one entry group have close meeting points. This bounds the squared group
masses uniformly in the numbers of leaves and entry groups. -/
noncomputable section
open Set Real Finset Filter
open scoped Topology
namespace Glass

variable {N : ℕ} {H₀ : ℝ → ℝ} {Y : Fin N → ℝ} {X : Fin N → ℝ → ℝ}
  {u s t w B : ℝ} {i j : Fin N}

/-- Use the diameter at the later hit. The principal wave and both leaves
are only required to be monotone up to entry, with no strictness. -/
theorem early_hit_distance (hc : IsCutProfile H₀) (hw : 0 < w) (hY : Monotone Y)
    (hN : N*w^2 ≤ B) (hB : B*w^2 < w)
    (hg : 0 < groupWeight H₀ w Y u i j)
    (hr : ∀ a ∈ Icc 0 u, 0 < groupWeight H₀ w Y a i j →
      X j a - X i a = Y j - Y i)
    (hx : MonotoneOn (X i) (Icc 0 u)) (hy : MonotoneOn (X j) (Icc 0 u))
    {D : ℝ → ℝ} (hd : AntitoneOn D (Icc 0 u))
    (hs : s ∈ Icc 0 u) (ht : t ∈ Icc 0 u)
    (hi : X i s = D s) (hj : X j t = D t) :
    |D s-D t| < w := by
  have h (a : ℝ) (ha : a ∈ Icc 0 u) : |X j a - X i a| < w := by
    have hp := group_earlier hc hw ha.2 hg
    exact (group_diameter (X := fun k => X k a) hc hw hY ha.1 hN hp (hr a ha hp)).trans_lt hB
  rcases le_total s t with hst|hts
  · rw [abs_of_nonneg (sub_nonneg.mpr (hd hs ht hst))]
    linarith [(abs_lt.mp (h t ht)).1,hx hs ht hst]
  · rw [abs_of_nonpos (sub_nonpos.mpr (hd ht hs hts))]
    linarith [(abs_lt.mp (h s hs)).2,hy ht hs hts]

variable {ι G P : Type*}

/-- The entry group and the principal wave together determine a target.
The separation hypothesis is only between distinct cells for the same wave. -/
theorem early_target_injective (hc : IsCutProfile H₀) (hw : 0 < w) (hY : Monotone Y)
    (hN : N*w^2 ≤ B) (hB : B*w^2 < w)
    (g : ι → G) (p : ι → P) (l : ι → Fin N) (D : P → ℝ → ℝ)
    (entry : G → ℝ) (hit : ι → ℝ)
    (hg : ∀ a b, g a = g b → 0 < groupWeight H₀ w Y (entry (g a)) (l a) (l b))
    (hr : ∀ a b, g a = g b → ∀ t ∈ Icc 0 (entry (g a)),
      0 < groupWeight H₀ w Y t (l a) (l b) → X (l b) t - X (l a) t = Y (l b) - Y (l a))
    (hx : ∀ a, MonotoneOn (X (l a)) (Icc 0 (entry (g a))))
    (hd : ∀ a, AntitoneOn (D (p a)) (Icc 0 (entry (g a))))
    (ht : ∀ a, hit a ∈ Icc 0 (entry (g a)))
    (he : ∀ a, X (l a) (hit a) = D (p a) (hit a))
    (hs : ∀ a b, a ≠ b → p a = p b → w ≤ |D (p a) (hit a)-D (p b) (hit b)|) :
    Function.Injective (fun a => (g a,p a)) := by
  intro a b h
  obtain ⟨hab,hp⟩ := Prod.mk.inj h
  by_contra hn
  have h₁ := hs a b hn hp
  rw [← hp] at h₁
  exact h₁.not_gt (early_hit_distance hc hw hY hN hB (hg a b hab) (hr a b hab)
    (hx a) (by rw [hab]; exact hx b) (hd a) (ht a) (by rw [hab]; exact ht b)
    (he a) (by rw [hp]; exact he b))

variable [Fintype ι] [Fintype G] [Fintype P] [DecidableEq G]
  {g : ι → G} {p : ι → P} {m : ι → ℝ} {δ L : ℝ}

omit [Fintype G] in
theorem early_mass_bound (hinj : Function.Injective (fun a => (g a,p a)))
    (hδ : 0 ≤ δ) (hm : ∀ a, m a ≤ δ) (k : G) :
    entryMass g m k ≤ (Fintype.card P : ℝ)*δ := by
  classical
  let S := univ.filter (fun i => g i = k)
  have hcard : S.card ≤ Fintype.card P := by
    rw [← Finset.card_univ]
    apply card_le_card_of_injOn p
    · exact fun _ _ => mem_univ _
    intro a ha b hb hab
    exact hinj (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab)
  rw [entryMass,← sum_filter]
  calc
    _ ≤ ∑ _ ∈ S, δ := sum_le_sum fun a _ => hm a
    _ = (S.card : ℝ)*δ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hδ

theorem early_entry_squares (hinj : Function.Injective (fun a => (g a,p a)))
    (hδ : 0 ≤ δ) (hm : ∀ a, m a ∈ Icc 0 δ) (ht : ∑ a, m a ≤ L) :
    ∑ k, (entryMass g m k)^2 ≤ (Fintype.card P : ℝ)*δ*L := by
  have hsum : ∑ k, entryMass g m k = ∑ a, m a := by
    unfold entryMass
    rw [sum_comm]
    simp
  calc
    _ ≤ ∑ k, ((Fintype.card P : ℝ)*δ)*entryMass g m k := by
      apply sum_le_sum
      intro k _
      rw [sq]
      refine mul_le_mul_of_nonneg_right (early_mass_bound hinj hδ (fun a => (hm a).2) k) ?_
      exact sum_nonneg fun a _ => by split; exact (hm a).1; exact le_rfl
    _ ≤ _ := by
      rw [← mul_sum,hsum]
      exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem early_sqrt_bound (hinj : Function.Injective (fun a => (g a,p a)))
    {C : ℝ} (hC : 0 ≤ C) (hm : ∀ a, m a ∈ Icc 0 (C*√w)) (ht : ∑ a, m a ≤ L) :
    ∑ k, (entryMass g m k)^2 ≤ (Fintype.card P : ℝ)*C*L*√w := by
  exact (early_entry_squares hinj (by positivity) hm ht).trans_eq (by ring)

/-- At fixed generations the number of principal waves stays fixed. The
target and group index types may both vary with the mesh. -/
theorem early_squares_vanish {A U : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (U n)]
    [∀ n, DecidableEq (U n)] {C : ℝ} (hC : 0 ≤ C) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0))
    (g : ∀ n, A n → U n) (p : ∀ n, A n → P) (m : ∀ n, A n → ℝ)
    (hinj : ∀ n, Function.Injective (fun a => (g n a,p n a)))
    (hm : ∀ n a, m n a ∈ Icc 0 (C*√(d n))) (ht : ∀ n, ∑ a, m n a ≤ L) :
    Tendsto (fun n => ∑ k, (entryMass (g n) (m n) k)^2) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => sum_nonneg fun _ _ => sq_nonneg _)
    (fun n => early_sqrt_bound (hinj n) hC (hm n) (ht n)) ?_
  simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp hd).const_mul ((Fintype.card P : ℝ)*C*L)

end Glass
