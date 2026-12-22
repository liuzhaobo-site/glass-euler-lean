import Paper.Sections.EntrySplit
import Paper.Sections.EarlySize

/-! §9.1. Squared entry mass of all earlier targets. Count only
designated d waves, even when the table S has extra principal labels. -/
noncomputable section
open Set Real
open scoped Classical
namespace Glass

variable {γ c b H : ℝ} {H₀ φ : ℝ → ℝ} {L N n : ℕ}
    {κ ν : Type} [Fintype κ] [Fintype ν]
    {J : Finset (Fin L)} {tag : CellTag (Fin L) N n}
    {F : MeshRun (Fin L) κ ν N n H} {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
    {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
    {y : ν → ℝ} {O S : Finset κ} [Nonempty (↥S)]

theorem AllPass.early_square_bound (ha : AllPass γ J tag W F r i y O φ)
    (hv : F.Valid γ (reference γ) c b) (hi : F.Seeded J z tag) (hz : F.update J c b = z)
    (hp : PrincipalTable F i S) (hc : IsCutProfile H₀)
    (hs : SharedSpeed F.a H₀ (meshWidth 0 N)) (hb : b ∈ Ioc (0:ℝ) 1) (hc' : c ≤ 1)
    (hsep : ∀ t ∈ Icc 0 H, ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
      (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t)
    (j : Fin (n+1))
    (he : EntrySystem H (groupWeight H₀ (meshWidth 0 N) (fun l => F.a.X l 0))
      (waveInside (fun v : S => F.d.X v) H j.val F.a.X))
    (hm : ∀ l s t, s ∈ Icc 0 H → t ∈ Icc 0 H → s ≤ t → F.a.m l t ≤ 2*F.a.m l s)
    {K : ℝ} (hK : 0 ≤ K)
    (hbnd : ∀ k u, ∀ t ∈ Icc 0 H, F.a.m (tag k u) t ≤ K*√(meshWidth 0 N)) :
    earlySquare F H₀ S tag j ≤ 11*4^n*K*(6*generationMass c b 0)*√(meshWidth 0 N) := by
  let A := EarlyLabels F H₀ S tag j
  let a := fun q : A => tag q.val.1 q.val.2
  let T := Finset.univ.image (Function.uncurry i)
  let p := fun q : A => (⟨i q.val.1 q.val.2,Finset.mem_image.mpr
    ⟨q.val,Finset.mem_univ _,rfl⟩⟩ : ↥T)
  have hI : Function.Injective (fun q => (earlyClass F H₀ S tag j q,p q)) := by
    intro q q' h
    exact ha.early_injective hi hz hp hc hs hb.1 hsep j
      (congrArg (fun x => (x.1,x.2.val)) h)
  have hL (q : A) : earlyMass F H₀ S tag j q ∈ Icc 0 (K*√(meshWidth 0 N)) := by
    refine ⟨entryLeaf_nonneg he _,?_⟩
    unfold earlyMass waveLeaf entryLeaf
    dsimp only
    split
    · rename_i ht
      exact hbnd _ _ _ (he.first_least (right_mem_Icc.mpr he.nonneg) ht).1.1
    · positivity
  have ht : ∑ q, earlyMass F H₀ S tag j q ≤ 6*generationMass c b 0 := by
    have ha' : Function.Injective a := fun _ _ h => Subtype.ext (hi.distinct h)
    have h₀ := left_mem_Icc.mpr he.nonneg
    calc
      _ ≤ ∑ q : A, 2*F.a.m (a q) 0 :=
        Finset.sum_le_sum fun q _ => entryLeaf_le_initial he hm (a q)
      _ ≤ ∑ l, 2*F.a.m l 0 := by
        rw [← Finset.sum_image (f := fun l => 2*F.a.m l 0) ha'.injOn]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun l _ _ => mul_nonneg (by norm_num) (F.a.pos l 0 h₀))
      _ = 2*F.a.total 0 := by simp [TrialBand.total,runningMass,Finset.mul_sum]
      _ ≤ _ := by linarith only [(hv.init.acoustic hb.1.le).1]
  have hcard : (Fintype.card (↥T) : ℝ) ≤ 11*4^n := by
    rw [Fintype.card_coe]
    exact ha.principal_count hv he.nonneg hb hc'
  have hb₀ := hb.1
  have hM : 0 ≤ generationMass c b 0 := by unfold generationMass; positivity
  exact (early_sqrt_bound hI hK hL ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard hK) (by positivity)) (sqrt_nonneg _))

end Glass
