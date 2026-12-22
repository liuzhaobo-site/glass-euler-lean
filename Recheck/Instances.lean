import StrongSubmission12
open Glass Glass.Submission12 Set MeasureTheory

noncomputable section
namespace Recheck21
-- TeX 82–91. The datum and target are distinct physical states.
theorem global_example (η : ℝ) (hη : 0 < η) :
    ∃ T : ℝ, 0 < T ∧ ∃ w : Path,
      Admissible 2 1 T (fun t x => conserved 2 (w t x)) ∧
      TimeLip 1 T w ∧ SliceEq 1 (w 0) (const (triple 1 0 1)) ∧
      SliceEq 1 (w T) (const (triple 1 0 2)) ∧
      ∀ t ∈ Icc 0 T, tv 1 (w t) ≤ ENNReal.ofReal η := by
  have h : entropyW 2 (triple 1 0 1) < entropyW 2 (triple 1 0 2) := by
    change Real.log (1 * (1:ℝ)^(2:ℝ)) < Real.log (2 * (1:ℝ)^(2:ℝ))
    simpa using Real.log_pos (show (1:ℝ)<2 by norm_num)
  obtain ⟨ε,T,hε,hT,hf⟩ := theorem_2_1 2 1 (by norm_num) one_pos (triple 1 0 1) (triple 1 0 2)
    (show (0:ℝ)<1 ∧ (0:ℝ)<1 from ⟨one_pos,one_pos⟩)
    (show (0:ℝ)<1 ∧ (0:ℝ)<2 from ⟨one_pos,by norm_num⟩) h η hη
  obtain ⟨w,hw,_,hl,hi,he,hv⟩ := hf _ (near_const hε.le _)
  exact ⟨T,hT,w,hw,hl,hi,he,hv⟩

-- TeX 97–112. A nonempty compact reference set, feasible positive
-- radii and the entropy-neutral branch for every length.
theorem pair_example {γ L : ℝ} (hg : 1 < γ) (hL : 0 < L)
    {p : State} (hp : Physical γ p) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
    ComparableMin (FreeTimes γ L p ρ δ) a A (L * (1 + δ / ρ^3)) ∧
    ∀ q, Physical γ q → p ≠ q → ‖q-p‖ ≤ δ → entropy γ q = entropy γ p →
      ComparableMin (PairTimes γ L p ρ p q) a A L := by
  obtain ⟨c,r,C,a,A,hc,hr,_,ha,hA,H⟩ :=
    theorem_2_2 γ hg {p} isCompact_singleton (singleton_subset_iff.mpr hp)
  obtain ⟨hf,_,ht,_⟩ := H p (mem_singleton p) L r (c*r) hL hr le_rfl (by positivity) le_rfl
  refine ⟨r,c*r,hr,by positivity,a,A,ha,hA,hf,?_⟩
  intro q hq hn hd he
  have h := (ht p q hp hq hn (by simpa using (mul_pos hc hr).le) hd).2 (by rw [he]; simp)
  simpa [he] using h

-- TeX 245–250. The quantified input ball contains a datum at admissible b,j.
theorem termination_example {γ L : ℝ} (hg : 1 < γ) (hL : 0 < L)
    {p : State} (hp : Physical γ p) :
    ∃ T ρ : ℝ, 0 < ρ ∧ ∃ q, Reach γ L T p ρ (const p) q := by
  obtain ⟨c,C,r,hc,hC,hr,H⟩ :=
    proposition_2_1 γ hg {p} isCompact_singleton (singleton_subset_iff.mpr hp)
  let b := min (min r c) 1
  have hb : 0 < b := lt_min (lt_min hr hc) one_pos
  have hb' : b ≤ min r c := min_le_left _ _
  have h : (↑(1:ℕ):ℝ)*b^2 ≤ c := by
    rw [Nat.cast_one,one_mul,sq]
    exact (mul_le_of_le_one_right hb.le (min_le_right _ _)).trans (hb'.trans (min_le_right _ _))
  obtain ⟨T,hT,_,q,hq,U,hu,hbgt,hi,he,_⟩ := H p (mem_singleton p) L b hL hb
    (hb'.trans (min_le_left _ _)) 1 le_rfl h _ (near_const (by positivity) p)
  exact ⟨T,C*b,by positivity,q,hT,hq,U,hu,hbgt,hi,he⟩

end Recheck21
