import Paper.Sections.EntrySquare

/-! §9.1. At and above the entry generation, assigned targets carry
at most four times the generation budget at their first entries. -/
open Set
open Finset (sum_le_sum_of_injOn mem_filter mem_image mem_range)
namespace Glass

theorem generation_filter_tail {c b : ℝ} (hb : 0 ≤ b) (j n : ℕ) :
    (∑ k : Fin n with j ≤ k.val, generationMass c b k.val) ≤ 2 * generationMass c b j := by
  refine le_trans ?_ (generation_tail hb j n)
  apply sum_le_sum_of_injOn (fun k : Fin n => k.val - j)
  · intro k hk l hl he
    have h₁ := (mem_filter.mp hk).2
    have h₂ := (mem_filter.mp hl).2
    exact Fin.ext (by dsimp at he; omega)
  · intro u hu
    obtain ⟨k,_,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (by omega)
  · intro k hk
    rw [Nat.add_sub_of_le (mem_filter.mp hk).2]
  · intro k _ _
    unfold generationMass
    positivity

theorem TrialRun.Seeded.late_initial {ι κ ν α : Type} [Fintype κ] [Fintype ν] [Fintype α]
    {H c b : ℝ} {n : ℕ} {F : TrialRun ι κ ν α n H} {J : Finset ι} {z : Slot J n α}
    {tag : Fin n → α → ι} (hi : F.Seeded J z tag) (hz : F.update J c b = z)
    (hc : 0 < c) (hb : 0 < b) (j : ℕ) :
    (∑ k : Fin n with j ≤ k.val, ∑ u, F.a.m (tag k u) 0) ≤ 2 * generationMass c b j := by
  refine le_trans (Finset.sum_le_sum ?_) (generation_filter_tail hb.le j n)
  intro k _
  simp_rw [hi.realized hz]
  exact scaledTarget_sum (by unfold generationMass; positivity) _

theorem entryLeaf_le_initial {L : ℕ} {H w : ℝ} {H₀ : ℝ → ℝ}
    {a : TrialBand (Fin L) .a H} {inside : Fin L → ℝ → Prop}
    (he : EntrySystem H (groupWeight H₀ w (fun i => a.X i 0)) inside)
    (hm : ∀ l s t, s ∈ Icc 0 H → t ∈ Icc 0 H → s ≤ t → a.m l t ≤ 2*a.m l s)
    (l : Fin L) : entryLeaf a H₀ w inside l ≤ 2*a.m l 0 := by
  have h₀ := left_mem_Icc.mpr he.nonneg
  unfold entryLeaf
  dsimp only
  split
  · rename_i hin
    have ht := (he.first_least (right_mem_Icc.mpr he.nonneg) hin).1.1
    exact hm l 0 _ h₀ ht ht.1
  exact mul_nonneg (by norm_num) (a.pos l 0 h₀)

theorem late_targets {γ H : ℝ} (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {φ H₀ : ℝ → ℝ} {S : Finset κ} [Nonempty (↥S)],
      F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → F.update J c b = z → IsCutProfile H₀ →
      ∀ j : Fin (n+1),
        (∑ k : Fin (n+1) with j.val ≤ k.val, ∑ u,
          entryLeaf F.a H₀ (meshWidth 0 N) (waveInside (fun i : S => F.d.X i) H j.val F.a.X)
            (tag k u)) ≤ 4 * generationMass c b j.val := by
  obtain ⟨ε,hε,hm⟩ := entry_mass_control hg hH
  refine ⟨ε,hε,?_⟩
  intro b hb c hc κ ν _ _ L N n J tag F W z r i y O φ H₀ S _ hv ha hi hz hp j
  have he := wave_entry_system (j := j.val) (K := fun k : S => F.d.A k)
    (D := fun k : S => F.d.X k) hH hp ha.mesh.small.1 (fun k => F.d.lip k)
    (fun k => (ha.mesh.right k).1) F.a.lip hv.vel
  calc
    _ ≤ ∑ k : Fin (n+1) with j.val ≤ k.val, ∑ u, 2 * F.a.m (tag k u) 0 :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun u _ =>
        entryLeaf_le_initial he (hm b hb c hc hv) (tag k u)
    _ = 2 * ∑ k : Fin (n+1) with j.val ≤ k.val, ∑ u, F.a.m (tag k u) 0 := by
      simp_rw [Finset.mul_sum]
    _ ≤ 2 * (2 * generationMass c b j.val) :=
      mul_le_mul_of_nonneg_left (hi.late_initial hz hc.1 hb.1 j.val) (by norm_num)
    _ = _ := by ring

end Glass
