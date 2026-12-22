import Next.Train

open Set
namespace Glass

theorem train_profile {n : ℕ} {c b : ℝ} (h : TrainData n c b)
    (hb : 0 ≤ b) (hc : c ≤ 1) :
    Antitone (trainQ b h.w h.z) ∧ (∀ x, trainQ b h.w h.z x ∈ Icc b (2*b)) ∧
    eVariationOn (fun x => trainQ b h.w h.z (x-1)) (Ioo (0:ℝ) 1) ≤ ENNReal.ofReal b := by
  have hm : Antitone (trainQ b h.w h.z) := by
    intro x y hxy
    unfold trainQ
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro i _
    by_cases hy : y < -h.z i
    · simp [hy, hxy.trans_lt hy]
    simp only [ite_eq_right hy]
    split
    · exact h.nonneg _
    · exact le_rfl
  have hr (x : ℝ) : trainQ b h.w h.z x ∈ Icc b (2*b) := by
    unfold trainQ
    refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_),?_⟩
    · split
      · exact h.nonneg _
      · exact le_rfl
    rw [two_mul]
    apply add_le_add le_rfl
    have hs : Real.sqrt c ≤ 1 := by simpa using Real.sqrt_le_sqrt hc
    refine le_trans ?_ (h.total.trans ((mul_le_mul_of_nonneg_right hs hb).trans_eq (one_mul b)))
    exact Finset.sum_le_sum fun i _ => by split <;> first | exact le_rfl | exact h.nonneg _
  refine ⟨hm,hr,?_⟩
  have hmono : AntitoneOn (fun x => trainQ b h.w h.z (x-1)) (Ioo 0 1) :=
    fun _ _ _ _ hxy => hm (by linarith only [hxy])
  have hto : MapsTo (fun x => trainQ b h.w h.z (x-1)) (Ioo 0 1) (Icc b (2*b)) :=
    fun _ _ => hr _
  exact (eVariationOn.comp_le_of_antitoneOn id _ hmono hto).trans_eq
    (by rw [eVariationOn_id_Icc,show 2*b-b = b by ring])

end Glass
