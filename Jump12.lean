import Paper.Sections.Classification
import Paper.Sections.EntropyPair
import Paper.Sections.Hugoniot

open Set Real
namespace Glass.New12

variable {γ s b : ℝ} {u v : State}

/-- The convex entropy inequality on an oriented jump x = s t. -/
theorem jump_all_pairs (hg : 1 < γ) (hu : Physical γ u) (hv : Physical γ v)
    (h : s • (v-u) = flux γ v - flux γ u) :
    (∀ E Q, EntropyPair γ E Q → Q v-Q u ≤ s*(E v-E u)) ↔
      0 ≤ -s*(entropy γ v-entropy γ u) := by
  constructor
  · intro H
    have h₀ := H _ _ (neg_entropy_pair hg)
    linarith
  intro hs E Q hq
  obtain ⟨a,b,c,d,g,_,hm,he,hf⟩ := classify_entropy hg hq
  have hj (i : Fin 3) : flux γ v i - flux γ u i = s*(v i-u i) := by
    exact congrArg (fun z : State => z i) h.symm
  have hn : 0 ≤ s * (g (entropy γ v)-g (entropy γ u)) := by
    rcases lt_trichotomy s 0 with hneg|rfl|hpos
    · apply mul_nonneg_of_nonpos_of_nonpos hneg.le
      exact sub_nonpos.mpr (hm (sub_nonneg.mp (nonneg_of_mul_nonneg_right hs (neg_pos.mpr hneg))))
    · simp
    · apply mul_nonneg hpos.le
      apply sub_nonneg.mpr
      apply hm
      apply sub_nonpos.mp
      by_contra! hp
      exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hpos) hp).not_ge hs
  rw [he u hu,he v hv,hf u hu,hf v hv]
  linarith only [hn,congrArg (fun x : ℝ => a*x) (hj 0),
    congrArg (fun x : ℝ => b*x) (hj 1),congrArg (fun x : ℝ => c*x) (hj 2)]

theorem contact_eq (hg : 1 < γ) (hu : Physical γ u) (hv : Physical γ v)
    (h : flux γ v = flux γ u) :
    v 1 = u 1 ∧ pressure γ v = pressure γ u ∧
      ∀ E Q, EntropyPair γ E Q → Q v = Q u := by
  have h₀ : -v 1 = -u 1 := congrArg (fun z : State => z 0) h
  refine ⟨neg_injective h₀,congrArg (fun z : State => z 1) h,?_⟩
  intro E Q hq
  obtain ⟨_,_,_,_,_,_,_,_,hf⟩ := classify_entropy hg hq
  rw [hf v hv,hf u hu,h]

/-- Compare the signed RH speed with every intermediate log-pressure
increment on the same branch, keeping the left state fixed. -/
def Liu (γ : ℝ) (u : State) (s b : ℝ) : Prop :=
  ∀ θ ∈ Icc (0:ℝ) 1,
    s ≤ if s < 0 then -shockSpeed γ u (θ*b) else shockSpeed γ u (θ*b)

theorem liu_iff (hg : 1 < γ) (hu : Physical γ u) (hs : s ≠ 0)
    (hspeed : |s| = shockSpeed γ u b) :
    Liu γ u s b ↔ 0 ≤ -s * jump γ b := by
  have hm := shockSpeed_strictMono hg hu
  have hj := jump_strictMono hg
  have hz : jump γ 0 = 0 := by simp
  rcases hs.lt_or_gt with hn|hp
  · rw [abs_of_neg hn] at hspeed
    simp only [Liu,ite_eq_left hn]
    constructor
    · intro H
      have h := H 0 (by simp)
      rw [zero_mul] at h
      have hb : 0 ≤ b := hm.le_iff_le.mp (by linarith)
      exact mul_nonneg (neg_nonneg.mpr hn.le) (hz.symm.trans_le (hj.monotone hb))
    · intro h θ hθ
      have hb := hj.le_iff_le.mp (hz.trans_le (nonneg_of_mul_nonneg_right h (neg_pos.mpr hn)))
      have h' := hm.monotone (mul_le_of_le_one_left hb hθ.2)
      linarith
  rw [abs_of_pos hp] at hspeed
  simp only [Liu,ite_eq_right hp.not_gt]
  constructor
  · intro H
    have h := H 0 (by simp)
    rw [zero_mul] at h
    have hb := hm.le_iff_le.mp (hspeed.symm.trans_le h)
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp.le) ((hj.monotone hb).trans_eq hz)
  · intro h θ hθ
    have hb : b ≤ 0 := by
      by_contra! hb
      exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (jump_pos hg hb)).not_ge h
    exact hspeed.trans_le (hm.monotone (by nlinarith [mul_nonneg (sub_nonneg.mpr hθ.2) (neg_nonneg.mpr hb)]))

end Glass.New12

