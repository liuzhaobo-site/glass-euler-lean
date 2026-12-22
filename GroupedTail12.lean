import GridCharge12
import Tail12

/-! Fix one label and collect every target that can still share a group
with it at or after the target's assigned passage. There is at most one
such target on each principal wave, even allowing different times. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Classical
namespace Glass.Reverse12

variable {H t w y δ : ℝ} {L m N : ℕ} {a : TrialBand (Fin L) .a H} {H₀ φ : ℝ → ℝ}
  {Z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {B : Fin L → ℝ}
  {tag : Fin m × Fin (10*N) → Fin L} {τ : Fin m × Fin (10*N) → ℝ}

def grouped (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ) (w t : ℝ) (l j : Fin L) :=
  0 < groupWeight H₀ w (fun i => a.X i 0) t l j

def stoppedSet (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ)
    (tag : Fin m × Fin (10*N) → Fin L) (τ : Fin m × Fin (10*N) → ℝ) (l : Fin L) :=
  Finset.univ.filter fun q => grouped a H₀ (meshWidth 0 N) (τ q) l (tag q)

def stopped (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ)
    (tag : Fin m × Fin (10*N) → Fin L) (τ : Fin m × Fin (10*N) → ℝ) (l : Fin L) :=
  (stoppedSet a H₀ tag τ l).image tag

theorem stopped_card (hc : IsCutProfile H₀) (hN : 0 < N)
    (hs : SharedSpeed a H₀ (meshWidth 0 N))
    (ht : ∀ q, τ q ∈ Icc 0 H)
    {Y : Fin m → ℝ → ℝ}
    (hX : ∀ q, MonotoneOn (a.X (tag q)) (Icc 0 H))
    (hY : ∀ i, AntitoneOn (Y i) (Icc 0 H))
    (hpass : ∀ q, a.X (tag q) (τ q) = meshCenter N q.2 ∧ Y q.1 (τ q) = meshCenter N q.2)
    (l : Fin L) : (stopped a H₀ tag τ l).card ≤ m := by
  let S := stoppedSet a H₀ tag τ l
  have hw := mesh_width_pos 0 hN
  have hb : τ '' (S : Set _) ⊆ Icc 0 H := by
    rintro t ⟨q,_,rfl⟩
    exact ht q
  refine Finset.card_image_le.trans (sparse_partners (ω := meshWidth 0 N)
    S Prod.fst τ (fun q => meshCenter N q.2) (fun q => a.X (tag q)) Y
    (fun q _ => hpass q) (fun i => (hY i).mono hb) (fun q _ => (hX q).mono hb) ?_ ?_)
  · exact fun i _ j _ e h => meshCenter_separated hN i.2 j.2 (fun hj => h (Prod.ext e hj))
  intro i hi j hj h
  have hx := a.group_distance hc hw (ht i) hs.1 hs.2.1
    (show grouped a H₀ (meshWidth 0 N) (τ i) l (tag i) from (Finset.mem_filter.mp hi).2)
    (hs.2.2 l (tag i))
  have hy := a.group_distance hc hw (ht i) hs.1 hs.2.1
    (group_earlier hc hw h (show grouped a H₀ (meshWidth 0 N) (τ j) l (tag j) from
      (Finset.mem_filter.mp hj).2)) (hs.2.2 l (tag j))
  refine lt_of_le_of_lt (abs_sub_le (a.X (tag j) (τ i)) (a.X l (τ i)) (a.X (tag i) (τ i))) ?_
  rw [abs_sub_comm (a.X l (τ i))]
  linarith only [hw,hx,hy]

theorem late_mem (hc : IsCutProfile H₀) (hN : 0 < N) {q l}
    (hp : grouped a H₀ (meshWidth 0 N) t l (tag q)) (h : τ q ≤ t) :
    tag q ∈ stopped a H₀ tag τ l :=
  Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,group_earlier hc
    (mesh_width_pos 0 hN) h hp⟩,rfl⟩

theorem kernel_group (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (hs : SharedSpeed a H₀ w) (ht : t ∈ Icc 0 H) {j l : Fin L} (hj : j < l)
    (he : kernel H₀ φ w (orderedGap (fun i => a.X i 0) j l) (a.X j) y t ≠ 0) :
    grouped a H₀ w t j l ∧ grouped a H₀ w t l j ∧
    |a.X j t-y| ≤ 2*w ∧ |a.X l t-y| ≤ 2*w := by
  have hp : grouped a H₀ w t j l := by
    rw [grouped,groupWeight,cutArray,ite_eq_right hj.ne,cutWeight_pos hc hw]
    by_contra! hg
    exact he (by rw [kernel,(cutWeight_separated hc hw hg).2,abs_zero,zero_mul])
  have hd := a.group_distance hc hw ht hs.1 hs.2.1 hp (hs.2.2 j l)
  have hx : |a.X j t-y| < w := by
    have hh : (a.X j t-y)/w ∈ Ioo (-1:ℝ) 1 := hφ.support
      (subset_tsupport _ (right_ne_zero_of_mul he))
    rw [abs_lt]
    constructor <;> linarith only [(lt_div_iff₀ hw).mp hh.1,(div_lt_iff₀ hw).mp hh.2]
  refine ⟨hp,?_,by linarith only [hw,hx],?_⟩
  · rw [grouped,groupWeight_symm]
    exact hp
  linarith only [hw,hx,hd,abs_sub_le (a.X l t) (a.X j t) y]

end Glass.Reverse12
