import Next.CompactDiagonal
import Mathlib.Topology.MetricSpace.Thickening

open Set Metric Filter
open scoped Topology
namespace Glass.Tilt

variable {F : Velocities} {M : ℝ}

theorem tube_diagonal (K : Bool → Set (ℝ × ℝ × ℝ))
    (P : Bool → (ℝ × ℝ × ℝ) → Prop)
    (hK : ∀ i, IsCompact (K i))
    (hn : ∀ i x, x ∈ K i → ∀ᶠ y in 𝓝 x, P i y)
    (hf : ∀ i x, P i x → ContDiffAt ℝ 1 (F i) x) (hm : 1 ≤ M) :
    ∃ h C : ℝ, 0 < h ∧ 0 < C ∧ ∀ w : Bool → ℝ → ℝ,
      (∀ i, ContDiff ℝ 1 (w i)) → (∀ i, UniformContinuous (fderiv ℝ (w i))) →
      (∃ B : ℝ, ∀ i x, |w i x| ≤ B) → (∀ i x, ‖fderiv ℝ (w i) x‖ ≤ M-1) →
      ∃ z : Bool → ℝ × ℝ → ℝ, (∀ i x, z i (0,x) = w i x) ∧
        ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-h) h →
          (∀ i, ContDiffAt ℝ 1 (z i) p) ∧ (∀ i, |z i p - w i p.2| ≤ C*|p.1|) ∧
          ((∀ i, (p.2,w i p.2,w (!i) p.2) ∈ K i) →
            (∀ i, P i (pointArgs z i p)) ∧ diagonalAt F z p) := by
  have hh (i : Bool) : K i ⊆ interior {x | P i x} :=
    fun x hx => mem_interior_iff_mem_nhds.mpr (hn i x hx)
  choose r hr hsub using fun i => (hK i).exists_cthickening_subset_open
    isOpen_interior (hh i)
  let L := fun i => cthickening (r i) (K i)
  have hP (i : Bool) {x} (hx : x ∈ L i) : P i x := interior_subset (hsub i hx)
  obtain ⟨h,C,h₀,hC,H⟩ := compact_diagonal L (fun i => (hK i).cthickening)
    (fun i x hx => hf i x (hP i hx)) hm
  let δ := min (r false) (r true)
  have hd : 0 < δ := lt_min (hr false) (hr true)
  let k := min h (δ/C)
  refine ⟨k,C,lt_min h₀ (div_pos hd hC),hC,?_⟩
  intro w hw hu hb hdw
  obtain ⟨z,hz,hstep⟩ := H w hw hu hb hdw
  refine ⟨z,hz,?_⟩
  intro p hp
  have hpt : |p.1| < k := abs_lt.mpr hp
  obtain ⟨hc,he,hg⟩ := hstep p (abs_lt.mp (hpt.trans_le (min_le_left _ _)))
  refine ⟨hc,he,?_⟩
  intro hmem
  have hr' : C*|p.1| ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (hpt.le.trans (min_le_right _ _))
  have hL (i : Bool) : pointArgs z i p ∈ L i := by
    have hi : δ ≤ r i := by
      cases i
      · exact min_le_left _ _
      · exact min_le_right _ _
    refine mem_cthickening_of_dist_le _ _ _ _ (hmem i) ?_
    simp only [pointArgs, Prod.dist_eq,dist_self,Real.dist_eq,max_le_iff]
    exact ⟨(hr i).le,(he i).trans (hr'.trans hi),(he (!i)).trans (hr'.trans hi)⟩
  exact ⟨fun i => hP i (hL i),hg hL⟩

end Glass.Tilt

