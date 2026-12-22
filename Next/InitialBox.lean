import Next.SafeTube
import Next.ConeUnique

noncomputable section
open Real Set
namespace Glass.Tilt

def startBox (I : Set ℝ) (h : ℝ) : Set Plane := Icc (-h) h ×ˢ I

variable {γ d r : ℝ} {S : ℝ → ℝ} {I : Set ℝ} {B A : Set State}
  {g : State → State} {V : ℝ → State}

theorem initial_startBox (hg : 1 < γ) (hk : r < d) (hs : ContDiff ℝ 2 S)
    (hI : IsCompact I) (hB : IsCompact B) (ha : IsOpen A)
    (hr : ∀ y ∈ B, Physical γ (g y) ∧ ContDiffAt ℝ 1 g y ∧ g y ∈ A)
    (hV : ContDiff ℝ 1 V) (h₀ : ∀ x, V x ∈ B ∧ entropy γ (g (V x)) = S x ∧
      1/EulerSound γ (g (V x)) ≤ d-2*(d-r)) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ 1 ∧ ∃ z : Bool → Plane → ℝ,
      (∀ i, ∀ x ∈ I, z i (0,x) = chartInv γ g i (V x)) ∧
      ∀ p ∈ startBox I ((d-r)*ℓ), safeAt γ d r d S A z p := by
  let K := chartRange γ d r g S I B
  have hK : ∀ i, IsCompact (K i) := chartRange_compact hg hI hB hs.continuous
    (fun y hy => ⟨(hr y hy).1,(hr y hy).2.1⟩)
  have hp : ∀ i p, p ∈ K i → restartSafe γ d r S A i p := chartRange_safe hg hk
    (fun y hy => ⟨(hr y hy).1,(hr y hy).2.2⟩)
  let f := fun i => chartInv γ g i ∘ V
  have hf (i : Bool) (x : ℝ) : ContDiffAt ℝ 1 (f i) x := by
    obtain ⟨h,h',_⟩ := hr _ (h₀ x).1
    exact (chartInv_reg hg h h' i).comp x hV.contDiffAt
  choose w hw hkw he using fun i => cutoff_extend (f := f i) hI (fun x _ => hf i x)
  have hgt := fun i => compact_field (hw i) (hkw i)
  choose J hJ hj using fun i => (hgt i).2
  let M := max (J true) (J false)
  have hM (i : Bool) : J i ≤ M := by
    cases i
    · exact le_max_right _ _
    · exact le_max_left _ _
  have h₁ : 1 ≤ M+1 := le_add_of_nonneg_left ((hJ true).le.trans (hM true))
  obtain ⟨h,hh,H⟩ := safe_tube hg hs ha hk (Or.inr rfl) K hK hp h₁
  have hb (i x) : |w i x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (hj i x).1.trans (hM i)
  obtain ⟨z,hz,heq⟩ := H w hw (fun i => (hgt i).1) ⟨M,hb⟩
    (fun i x => (hj i x).2.trans ((hM i).trans (by simp)))
  have hk' := sub_pos.mpr hk
  let ℓ := min 1 (h/2/(d-r))
  have hℓ : 0 < ℓ := lt_min one_pos (div_pos (half_pos hh) hk')
  have hℓ' : (d-r)*ℓ ≤ h/2 := (le_div_iff₀' hk').mp (min_le_right _ _)
  refine ⟨ℓ,hℓ,min_le_left _ _,z,fun i x hx => (hz i x).trans (he i hx),?_⟩
  intro p hP
  refine heq p ((abs_le.mpr hP.1).trans_lt (hℓ'.trans_lt (half_lt_self hh))) ?_
  intro i
  rw [he i hP.2,he (!i) hP.2]
  exact ⟨(p.2,V p.2),⟨⟨⟨hP.2,(h₀ _).1⟩,(h₀ _).2.1⟩,(h₀ _).2.2⟩,rfl⟩

end Glass.Tilt

