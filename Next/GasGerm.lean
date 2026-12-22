import Next.ClassicalGas

open Real Filter Set
open scoped Topology
namespace Glass.Tilt

variable {γ a : ℝ} {q v S : ℝ → ℝ}

noncomputable def initialInvariant (γ : ℝ) (q v S : ℝ → ℝ) (i : Bool) (x : ℝ) :=
  zInvariant γ (orientation i) (q x) (v x) (S x)

theorem initialInvariant_smooth (hg : 1 < γ)
    (hq : ContDiff ℝ 1 q) (hv : ContDiff ℝ 1 v) (hs : ContDiff ℝ 2 S) (i : Bool) :
    ContDiff ℝ 1 (initialInvariant γ q v S i) := by
  have hs' : ContDiff ℝ 1 S := hs.of_le (by norm_num)
  unfold initialInvariant
  simp only [zInvariant_eq hg,zGap,gasH]
  fun_prop

theorem initial_args (hg : 1 < γ) {x : ℝ}
    (hc : 1/acousticC γ (q x) (S x) < a) (i : Bool) :
    validArgs γ a S i (x, initialInvariant γ q v S i x, initialInvariant γ q v S (!i) x) := by
  obtain ⟨hh,hp,_⟩ := gap_inverse hg (q x) (v x) (S x)
  have h₁ := one_div_pos.mpr (acousticC_pos hg (q x) (S x))
  cases i
  · refine ⟨hh,?_⟩
    simp only [slopeTime,orderedQ,initialInvariant,orientation,Bool.not_false,
      Bool.false_eq_true,ite_false,ite_true,hp,neg_div]
    linarith only [hc]
  · refine ⟨hh,?_⟩
    simp only [slopeTime,orderedQ,initialInvariant,orientation,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true,hp]
    linarith only [hc,h₁]

theorem gas_germ (hg : 1 < γ) (hq : ContDiff ℝ 1 q) (hv : ContDiff ℝ 1 v)
    (hs : ContDiff ℝ 2 S) (hc : ∀ x, 1/acousticC γ (q x) (S x) < a)
    (b : ℝ) :
    ∃ U : Plane → State,
      (∀ᶠ x in 𝓝 (1:ℝ), U (b-a*x,x) = gasState γ (q x) (v x) (S x)) ∧
      ∀ᶠ p in 𝓝 ((b-a,1) : Plane), SolvesAt γ U (p.2,p.1) := by
  let J : Set ℝ := Icc 0 2
  have hJ : IsCompact J := isCompact_Icc
  have h₁ : J ∈ 𝓝 (1:ℝ) := Icc_mem_nhds zero_lt_one (by norm_num)
  let f := initialInvariant γ q v S
  have hf := initialInvariant_smooth hg hq hv hs
  let L := fun (i : Bool) (x : ℝ) => (x,f i x,f (!i) x)
  let K := fun i => L i '' J
  have hk (i : Bool) : IsCompact (K i) :=
    hJ.image (continuous_id.prodMk ((hf i).continuous.prodMk (hf (!i)).continuous))
  have hu (i : Bool) : ∀ x ∈ K i, validArgs γ a S i x := by
    rintro _ ⟨x,_,rfl⟩
    exact initial_args hg (hc x) i
  choose w hw hkw he using fun i => cutoff_extend (f := f i) hJ
    (fun _ _ => (hf i).contDiffAt)
  have hB := fun i => compact_field (hw i) (hkw i)
  choose A hA hd using fun i => (hB i).2
  let B := max (A true) (A false)
  have hba (i : Bool) : A i ≤ B := by
    cases i
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hm : 1 ≤ B+1 := le_add_of_nonneg_left ((hA true).le.trans (hba true))
  obtain ⟨h,C,hh,_,H⟩ := classical_gas hg hs K hk hu hm
  have hwb : ∀ i x, |w i x| ≤ B := by
    intro i x
    rw [← Real.norm_eq_abs]
    exact (hd i x).1.trans (hba i)
  obtain ⟨z,hz,_,hsol⟩ := H w hw (fun i => (hB i).1) ⟨B,hwb⟩
    (fun i x => (hd i x).2.trans (by rw [add_sub_cancel_right]; exact hba i))
  let U := fun p : Plane => gasState γ (localQ γ a b S z p) (localV a b z p) (S p.2)
  refine ⟨U,?_,?_⟩
  · filter_upwards [h₁] with x hx
    have hw' (i : Bool) : w i x = f i x := he i hx
    have ht : localTilt a b (b-a*x,x) = (0,x) := by simp [localTilt]
    obtain ⟨_,h₃,h₄⟩ := gap_inverse hg (q x) (v x) (S x)
    simp only [U,localQ,localV,ht,hz,hw',f,initialInvariant,orientation,
      Bool.false_eq_true,ite_true,ite_false,h₃,h₄]
  · have ht : ∀ᶠ p in 𝓝 ((b-a,1) : Plane), (localTilt a b p).1 ∈ Ioo (-h) h := by
      apply ((localTilt_smooth a b).continuous.fst.tendsto ((b-a,1) : Plane)).eventually (p := fun t => t ∈ Ioo (-h) h)
      apply Ioo_mem_nhds <;> simp [localTilt,hh]
    have hx : ∀ᶠ p in 𝓝 ((b-a,1) : Plane), p.2 ∈ J :=
      (continuous_snd.tendsto ((b-a,1) : Plane)).eventually (p := fun x => x ∈ J) h₁
    filter_upwards [ht,hx] with p hp hj
    apply hsol b p hp
    intro i
    rw [he i hj,he (!i) hj]
    exact ⟨p.2,hj,rfl⟩

end Glass.Tilt

