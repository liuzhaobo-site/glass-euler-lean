import Paper.Sections.BandCost

/-! §§7.4,8.5. A measurable spatial selector on the closed mesh.
At a shared endpoint either adjacent cell is allowed. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Glass.LeafTable
variable {N : ℕ}

private def firstCover (hN : 0 < N) (mask : Fin (10*N) → Fin 2) : Fin (10*N) :=
  if h : ∃ u, mask u = 1 then h.choose else ⟨0,by omega⟩

def destination (hN : 0 < N) (x : ℝ) :=
  firstCover hN (fun u => if x ∈ meshCell 0 N u.val then 1 else 0)

theorem destination_measurable (hN : 0 < N) : Measurable (destination hN) := by
  have hm : Measurable (fun x : ℝ => fun u : Fin (10*N) =>
      if x ∈ meshCell 0 N u.val then (1:Fin 2) else 0) :=
    Measurable.of_eval fun u => Measurable.ite
      (show MeasurableSet (meshCell 0 N u.val) from measurableSet_Icc) measurable_const measurable_const
  exact (measurable_of_countable (firstCover hN)).comp hm

theorem destination_mem (hN : 0 < N) {x : ℝ} {u : Fin (10*N)}
    (hx : x ∈ meshCell 0 N u.val) : x ∈ meshCell 0 N (destination hN x).val := by
  let mask := fun i : Fin (10*N) => if x ∈ meshCell 0 N i.val then (1:Fin 2) else 0
  have he : ∃ i, mask i = 1 := ⟨u,by simp [mask,hx]⟩
  have hq : mask (destination hN x) = 1 := by
    change mask (firstCover hN mask) = 1
    rw [firstCover,dite_eq_left he]
    exact he.choose_spec
  by_contra hn
  simp [mask,hn] at hq

theorem destination_eq (hN : 0 < N) {x : ℝ} {u : Fin (10*N)}
    (hx : |x - meshCenter N u| < meshWidth 0 N / 2) : destination hN x = u := by
  have hm := (meshCenter_half _ _).mp (destination_mem hN ((meshCenter_half N u).mpr hx.le))
  by_contra hn
  have h := (meshCenter_separated hN _ _ hn).trans
    (abs_sub_le (meshCenter N (destination hN x)) x (meshCenter N u))
  rw [abs_sub_comm (meshCenter N (destination hN x)) x] at h
  linarith

end Glass.LeafTable
