import Paper.Sections.LocalMix

/-! §8.4. Relabel a finite mixed field without changing either the
switch set or the constants in its variation estimates. -/
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem LocalMix.relabel {ι κ : Type} [Fintype ι] [Fintype κ] {H : ℝ}
    {q : ℝ → ι → ℝ → ℝ} {Q : ℝ → κ → ℝ → ℝ}
    {R : ℝ → ι → GasMatrix} {T : ℝ → κ → GasMatrix}
    (h : LocalMix H q R) (e : ι ≃ κ)
    (hq : ∀ t i, Q t (e i) = q t i) (hr : ∀ t i, T t (e i) = R t i) :
    LocalMix H Q T := by
  have mix (s x : ℝ) (V : κ → GasMatrix) :
      mixR (fun i => Q s i x) V = mixR (fun i => q s i x) (V ∘ e) := by
    unfold mixR
    rw [← e.sum_comp (fun i => Q s i x • V i)]
    simp only [hq,Function.comp_apply]
  have rep (s : ℝ) (V : ι → GasMatrix)
      (hv : ∀ x, mixR (fun i => q s i x) (R s) = mixR (fun i => q s i x) V) (x : ℝ) :
      mixR (fun i => Q s i x) (T s) = mixR (fun i => Q s i x) (V ∘ e.symm) := by
    rw [mix,mix,show T s ∘ e = R s from funext (hr s),
      show (V ∘ e.symm) ∘ e = V by funext i; simp,hv x]
  obtain ⟨E,A,B,K,M,hA,hB,hK,hM,hs⟩ := h
  refine ⟨E,A,B,K,M,hA,hB,hK,hM,?_⟩
  intro s h₁ t h₂ hst he
  obtain ⟨hm,hd,U,W,hu,hw,hk,hb⟩ := hs s h₁ t h₂ hst he
  refine ⟨?_,?_,U ∘ e.symm,W ∘ e.symm,rep s U hu,rep t W hw,
    fun j => hk (e.symm j),fun j => hb (e.symm j)⟩
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [hq]
    exact hm i
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp only [hq]
    exact hd i

end Glass
