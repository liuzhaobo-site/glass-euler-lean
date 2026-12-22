import Next.InitialBox
import Next.JoinSection

open Set
namespace Glass.Tilt

theorem uniform_section {γ d r ℓ J : ℝ} {S : ℝ → ℝ} {A : Set State}
    {I : Set ℝ} {w : Bool → Plane → ℝ} (hg : 1 < γ) (hk : r < d)
    (hs : ContDiff ℝ 2 S) (ha : IsOpen A) (hl : 0 < ℓ)
    (hI : IsCompact I) (hJ : 0 < J)
    (hw : ∀ p ∈ startBox I ((d-r)*ℓ), safeAt γ d r d S A w p)
    (K : Bool → Set Args) (hK : ∀ i, IsCompact (K i))
    (hp : ∀ i p, p ∈ K i → restartSafe γ d r S A i p) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ (d-r)*ℓ/4 ∧
      ∀ x₀ : ℝ, x₀ ≤ 1 → Icc (x₀-ℓ) x₀ ⊆ I →
      ∀ f : Bool → Plane → ℝ,
        (∀ i, ∀ x ∈ Icc x₀ 1, let p : Plane := ((d-r)*(x-x₀),x)
          ContDiffAt ℝ 1 (f i) p ∧ ‖fderiv ℝ (f i) p‖ ≤ J ∧ pointArgs f i p ∈ K i) →
        (∀ i, w i (0,x₀) = f i (0,x₀) ∧ fderiv ℝ (w i) (0,x₀) = fderiv ℝ (f i) (0,x₀)) →
        ∃ z : Bool → Plane → ℝ,
          (∀ i, ∀ x ∈ Icc (x₀-ℓ) x₀, z i (0,x) = w i ((d-r)*(x-x₀),x)) ∧
          (∀ i, ∀ x ∈ Icc x₀ 1, z i (0,x) = f i ((d-r)*(x-x₀),x)) ∧
          ∀ p : Plane, p.1 ∈ Icc 0 τ → p.2 ∈ Icc (x₀-ℓ) 1 → safeAt γ d r r S A z p := by
  let D := startBox I ((d-r)*ℓ)
  have hD : IsCompact D := isCompact_Icc.prod hI
  let L := fun i => K i ∪ pointArgs w i '' D
  have hL (i : Bool) : IsCompact (L i) :=
    (hK i).union (profile_argument_image hD (fun p h => (hw p h).1) i)
  have hP : ∀ i p, p ∈ L i → restartSafe γ d r S A i p := by
    rintro i p (h|⟨u,hu,rfl⟩)
    · exact hp i p h
    · exact (hw u hu).2 i
  have hb (i : Bool) : ∃ C : ℝ, ∀ p ∈ D, ‖fderiv ℝ (w i) p‖ ≤ C :=
    hD.exists_bound_of_continuousOn (fun p h =>
      ((hw p h).1 i).1.continuousAt_fderiv one_ne_zero |>.continuousWithinAt)
  choose C hC using hb
  let M := max J (max (C true) (C false))
  have hJM : J ≤ M := le_max_left _ _
  have hM := hJ.trans_le hJM
  have hd := sub_pos.mpr hk
  have hm : 1 ≤ (1+(d-r))*M+1 := le_add_of_nonneg_left (by positivity)
  obtain ⟨h,hh,H⟩ := safe_tube hg hs ha hk (Or.inl rfl) L hL hP hm
  let τ := min (h/2) ((d-r)*ℓ/4)
  have ht : τ < h := (min_le_left _ _).trans_lt (half_lt_self hh)
  refine ⟨τ,lt_min (half_pos hh) (by positivity),min_le_right _ _,?_⟩
  intro x₀ hx hi f hf he
  have hin (x) (hu : x ∈ Icc (x₀-ℓ) x₀) : ((d-r)*(x-x₀),x) ∈ D := by
    refine ⟨⟨?_,?_⟩,hi hu⟩
    · rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith only [hu.1]) hd.le
    · exact (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hu.2)).trans
        (mul_pos hd hl).le
  have hbound (i : Bool) : C i ≤ M := by
    apply le_trans _ (le_max_right _ _)
    cases i
    · exact le_max_right _ _
    · exact le_max_left _ _
  obtain ⟨v,hleft,hright,hv,hu,ha',hd'⟩ := join_section (f := w) (g := f)
    (sub_le_self x₀ hl.le) hx hd.le hM.le
    (fun i x h => ⟨((hw _ (hin x h)).1 i).1,(hC i _ (hin x h)).trans (hbound i)⟩)
    (fun i x h => ⟨(hf i x h).1,(hf i x h).2.1.trans hJM⟩) he
  obtain ⟨z,hz,hstep⟩ := H v hv hu ha' (by simpa using hd')
  refine ⟨z,fun i x h => (hz i x).trans (hleft i x h),
    fun i x h => (hz i x).trans (hright i x h),?_⟩
  intro p ht' hx'
  refine hstep p (by rw [abs_of_nonneg ht'.1]; exact ht'.2.trans_lt ht) ?_
  intro i
  rcases le_total p.2 x₀ with h|h
  · have hu' : p.2 ∈ Icc (x₀-ℓ) x₀ := ⟨hx'.1,h⟩
    rw [hleft i _ hu',hleft (!i) _ hu']
    exact Or.inr ⟨_,hin _ hu',rfl⟩
  · have hu' : p.2 ∈ Icc x₀ 1 := ⟨h,hx'.2⟩
    rw [hright i _ hu',hright (!i) _ hu']
    exact Or.inl (hf i _ hu').2.2

end Glass.Tilt

