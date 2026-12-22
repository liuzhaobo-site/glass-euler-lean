import ClockRow12
import Next.AnchoredTrial

/-! The temporal restriction of a trial keeps all original events in
the subinterval. Flights outside it become zero-length copies of an
actual endpoint row. -/
noncomputable section
open Set MeasureTheory Filter Metric
namespace Glass.Cauchy12
open MixedGrid12

theorem shift_profile (γ u t : ℝ) (a : SlabData) :
    slabProfile γ (clockRow a u) t = slabProfile γ a (u+t) := by
  have he : slabPos (clockRow a u) t = slabPos a (u+t) := by
    funext i
    change a.a i + a.s i*u + a.s i*t = a.a i + a.s i*(u+t)
    ring
  unfold slabProfile
  rw [he]
  rfl

theorem shift_trial {γ L δ A B S u r : ℝ} {K : Set (ℝ × ℝ × ℝ)} {p : State} {U : Path}
    (ha : AnchoredTrial γ L 8 δ A B S K p U) (hu : 0 ≤ u) (hr : 0 ≤ r) (h₁ : u+r ≤ 8) :
    AnchoredTrial γ L r δ A B S K p (fun t => U (u+t)) := by
  obtain ⟨hd,N,t,ht,h₀,hN,hb⟩ := ha
  let v (k : ℕ) := max 0 (min r (t k-u))
  have hpos : 0 < N := by
    by_contra! hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    linarith
  have hstart : v 0 = 0 := by
    exact max_eq_left (min_le_of_right_le (by linarith))
  have hend : v N = r := by
    unfold v
    rw [min_eq_left (show r ≤ t N-u by linarith),max_eq_right hr]
  have hm : MonotoneOn v (Iic N) := by
    intro i hi j hj hij
    exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub (ht hi hj hij) le_rfl))
  refine ⟨hd,N,v,hm,hstart,hend,?_⟩
  intro k hk
  have hex : ∃ j < N, ∀ w ∈ Icc (v k) (v (k+1)), u+w ∈ Icc (t j) (t (j+1)) := by
    rcases le_or_gt (t (k+1)) u with h|h
    · obtain ⟨j,hj,he⟩ := partition_cover t hpos
        (show u ∈ Icc (t 0) (t N) from ⟨by linarith,by linarith⟩)
      refine ⟨j,hj,?_⟩
      intro w hw
      have hw' : w = 0 := le_antisymm
        (hw.2.trans (max_le le_rfl (min_le_of_right_le (sub_nonpos.mpr h))))
        ((le_max_left _ _).trans hw.1)
      rwa [hw',add_zero]
    rcases le_or_gt (u+r) (t k) with h'|h'
    · obtain ⟨j,hj,he⟩ := partition_cover t hpos
        (show u+r ∈ Icc (t 0) (t N) from ⟨by linarith,by linarith⟩)
      refine ⟨j,hj,?_⟩
      intro w hw
      have hw' : w = r := le_antisymm
        (hw.2.trans (max_le hr (min_le_left _ _)))
        ((le_max_of_le_right (le_min le_rfl (show r ≤ t k-u by linarith))).trans hw.1)
      rwa [hw']
    refine ⟨k,hk,?_⟩
    intro w hw
    have hl : t k-u ≤ w :=
      (le_max_of_le_right (le_min (by linarith) le_rfl)).trans hw.1
    have hr' : w ≤ t (k+1)-u := hw.2.trans (max_le (by linarith) (min_le_right _ _))
    exact ⟨by linarith,by linarith⟩
  obtain ⟨j,hj,he⟩ := hex
  obtain ⟨b,hb',hf,hp,hx,hy,hs⟩ := hb j hj
  refine ⟨clockRow b u,?_,hf,hp,hx,hy,hs⟩
  intro w hw
  obtain ⟨hn,hU⟩ := hb' _ (he w hw)
  rw [shift_profile]
  refine ⟨?_,hU⟩
  have hpos' : slabPos (clockRow b u) w = slabPos b (u+w) := by
    funext i
    change b.a i + b.s i*u + b.s i*w = b.a i + b.s i*(u+w)
    ring
  rwa [hpos']

end Glass.Cauchy12
