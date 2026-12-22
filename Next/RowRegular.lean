import Next.RowChoice

/-! §§7.3, 8.4. Dependence of the explicit pair on its columns and load.
For the uniform estimate only one of the two loads needs a bound. -/
noncomputable section
open Set
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem rowChoice_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X}
    {h : ℝ} (D : ℝ) {L O I S T : X → GasMatrix}
    (hl : ContinuousOn L s) (ho : ContinuousOn O s) (hi : ContinuousOn I s)
    (hs : ContinuousOn S s) (ht : ContinuousOn T s)
    (hn : ∀ x ∈ s, NearCrossing h (rowColumn D (L x) (O x) (I x) 0 1) (S x 0 1)
      (rowColumn D (L x) (O x) (I x) 2 2) (S x 2 2)) :
    ContinuousOn (fun x => rowChoice D (L x) (O x) (I x) (S x) (T x)) s := by
  have hr : ContinuousOn (fun x => rowColumn D (L x) (O x) (I x)) s :=
    (hl.add ((continuousOn_const (c := 1+D)).smul ho)).sub
      ((continuousOn_const (c := D)).smul hi)
  have entry {g : X → GasMatrix} (hg : ContinuousOn g s) (i j : Fin 3) :
      ContinuousOn (fun x => g x i j) s :=
    (show Continuous (fun M : GasMatrix => M i j) from
      continuous_id.matrix_elem i j).comp_continuousOn hg
  let p := fun x => rowChoice D (L x) (O x) (I x) (S x) (T x)
  obtain ⟨hf,hy⟩ := crossing_continuousOn (f := fun x => (p x).1) (y := fun x => (p x).2)
    (entry hr 0 1) (entry hs 0 1) (entry hr 2 2) (entry hs 2 2)
    (entry ht 0 1) (entry ht 2 2) hn (fun x hx => rowChoice_crossing (hn x hx) (T x))
  exact hf.prodMk hy

theorem rowColumn_sub_le {D ε : ℝ} {L O I L' O' I' : GasMatrix}
    (hD : D ∈ Icc (0:ℝ) 1) (hl : ‖L-L'‖ ≤ ε) (ho : ‖O-O'‖ ≤ ε)
    (hi : ‖I-I'‖ ≤ ε) :
    ‖rowColumn D L O I - rowColumn D L' O' I'‖ ≤ 4*ε := by
  have h₁ : 0 ≤ 1+D := add_nonneg zero_le_one hD.1
  have h₂ : 1+D ≤ 2 := by linarith only [hD.2]
  rw [show rowColumn D L O I - rowColumn D L' O' I' =
      (L-L') + (1+D) • (O-O') - D • (I-I') by
        simp only [rowColumn,smul_sub]
        abel]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h₁,
    abs_of_nonneg hD.1]
  linarith only [hl,mul_le_mul h₂ ho (norm_nonneg _) (by norm_num),
    mul_le_mul hD.2 hi (norm_nonneg _) zero_le_one]

theorem rowChoice_lip {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {D ε : ℝ} {L O I S T L' O' I' S' T' : GasMatrix},
      D ∈ Icc (0:ℝ) 1 →
      NearCrossing h (rowColumn D L O I 0 1) (S 0 1) (rowColumn D L O I 2 2) (S 2 2) →
      NearCrossing h (rowColumn D L' O' I' 0 1) (S' 0 1) (rowColumn D L' O' I' 2 2) (S' 2 2) →
      ‖T'‖ ≤ B →
      ‖L-L'‖ ≤ ε → ‖O-O'‖ ≤ ε → ‖I-I'‖ ≤ ε → ‖S-S'‖ ≤ ε → ‖T-T'‖ ≤ ε →
      ‖rowChoice D L O I S T - rowChoice D L' O' I' S' T'‖ ≤ K*ε := by
  refine ⟨(2 / min h 1) * (1 + (2 / min h 1) * (2*B)) * 12,by positivity,?_⟩
  intro D ε L O I S T L' O' I' S' T' hD hn hn' hb hl ho hi hs ht
  have hr := rowColumn_sub_le hD hl ho hi
  have hb' : |T' 0 1| + |T' 2 2| ≤ 2*B := by
    rw [two_mul]
    exact add_le_add ((gasMatrix_entry_le T' 0 1).trans hb) ((gasMatrix_entry_le T' 2 2).trans hb)
  have hrow := hn.lipschitz hn' (rowChoice_crossing hn T) (rowChoice_crossing hn' T') hb'
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  refine (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hrow.trans ?_)
  rw [mul_assoc _ 12 ε]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have entry {M M' : GasMatrix} {e : ℝ} (h : ‖M-M'‖ ≤ e) (i j : Fin 3) :
      |M i j - M' i j| ≤ e := (gasMatrix_entry_le (M-M') i j).trans h
  linarith only [entry hr 0 1,entry hs 0 1,entry hr 2 2,entry hs 2 2,
    entry ht 0 1,entry ht 2 2]

end Glass
