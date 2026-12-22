import Paper.Sections.OrdinaryShare
import Paper.Sections.OrdinaryLocal

/-! §8.3. Use the actual ordinary labels in each launch step. Extending
the step masses by zero permits different numbers of labels per step. -/
open Set Real MeasureTheory
open scoped Classical
namespace Glass

variable {ι κ ν σ : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype σ]
    {H h B V C K w t : ℝ} {φ : ℝ → ℝ} {a : TrialBand ι .a H} {d : TrialBand κ .d H}
    {k : TrialBand ν .k H} {P : ℝ → ℝ → CrossingBook ι κ ν}

theorem BookTrial.ordinary_interval (ht : BookTrial a d k P h B)
    (hs : TotalStrength a d k P C K V) (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B)
    (O : Finset κ) (g : κ → σ) (hz : ∀ i ∈ O, d.m i 0 = 0)
    (hshare : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ i ∈ O,
      (P s x).w i ≤ 4*√w*(∑ j with g j = g i, (P s x).w j))
    (hshape : ∀ i ∈ O, d.φ i = leafShape φ (w^5))
    (hφ : IsLeafKernel φ) (hw : 0 < w) (hw' : w ≤ 1/4) (hmem : t ∈ Icc 0 H)
    (hsep : ∀ i ∈ O, ∀ j ∈ O, g i = g j → 0 < d.m i t → 0 < d.m j t → i ≠ j →
      w/2 ≤ |d.X i t - d.X j t|) (L : ℝ) :
    (∫ x in Icc L (L+4*w^5), ∑ i ∈ O, d.labelDensity t x i) ≤
      (4*exp (K*V))*√w*(24*(2*B/h)*V^2) := by
  obtain ⟨b,hb,htot,hcap⟩ := ht.ordinary_share hs hH hh hB O g hz hshare
  let Y := fun (_ : σ) (i : κ) => d.X i t
  let m := fun (r : σ) (i : κ) => if i ∈ O ∧ g i = r then d.m i t else 0
  have hm (r i) : 0 ≤ m r i := by
    unfold m
    split
    · exact d.pos i t hmem
    exact le_rfl
  have hbound (r i) : m r i ≤ (4*exp (K*V))*√w*b r := by
    unfold m
    split
    · rename_i hi
      rw [← hi.2]
      exact hcap t hmem i hi.1
    exact mul_nonneg (by positivity) (hb r)
  have hpos {r i} (hp : 0 < m r i) : i ∈ O ∧ g i = r ∧ 0 < d.m i t := by
    unfold m at hp
    split at hp
    · rename_i hi
      exact ⟨hi.1,hi.2,hp⟩
    exact (lt_irrefl _ hp).elim
  have hdist (r i j) (hi : 0 < m r i) (hj : 0 < m r j) (hne : i ≠ j) :
      (w-w^5)/2 ≤ |Y r i-Y r j| := by
    obtain ⟨hi',hri,hmi⟩ := hpos hi
    obtain ⟨hj',hrj,hmj⟩ := hpos hj
    exact le_trans (by linarith [pow_pos hw 5] : (w-w^5)/2 ≤ w/2)
      (hsep i hi' j hj' (hri.trans hrj.symm) hmi hmj hne)
  have he (x : ℝ) : (∑ i ∈ O, d.labelDensity t x i) =
      ∑ r, ∑ i, m r i * leafShape φ (w^5) (x-Y r i) := by
    rw [Finset.sum_comm,← Finset.sum_filter_of_ne (s := Finset.univ)
      (p := fun i => i ∈ O) (by
        intro i _ hi
        by_contra h
        simp [m,h] at hi)]
    rw [show Finset.univ.filter (fun i => i ∈ O) = O by ext; simp]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [m,Y,hi,ite_mul,TrialBand.labelDensity,hshape i hi]
  simp_rw [he]
  exact (ordinary_integral_le hφ hw Y m hm _).trans
    ((local_leaf_mass hφ hw hw' Y m b hdist hm hb (by positivity) hbound htot L).trans_eq
      (by ring))

end Glass
