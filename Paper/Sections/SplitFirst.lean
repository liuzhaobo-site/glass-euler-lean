import Paper.Sections.SplitFirstFamily

/-! §8.3. Only gaps whose initial centre distance is at least w⁴/2 can
split. Use a common first-contact time for these finitely many pairs.
While two labels still share their group their gap derivative is zero. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Classical
namespace Glass
variable {L : ℕ} {H w V K t : ℝ} {H₀ : ℝ → ℝ}
    {κ ν : Type} {a : TrialBand (Fin L) .a H}
    {F : TrialBand κ .d H} {G : TrialBand ν .k H}

def splitGap (a : TrialBand (Fin L) .a H) (w : ℝ) (i j : Fin L) (t : ℝ) :=
  a.X j t - a.X i t - 2*w^5

def AdjacentSplit (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ) (w t : ℝ) : Prop :=
  ∀ i j : Fin L, j.val = i.val + 1 →
    groupWeight H₀ w (fun l => a.X l 0) t i j = 0 → 2*w^5 ≤ a.X j t - a.X i t

def SplitDifferential [Fintype κ] [Fintype ν] (a : TrialBand (Fin L) .a H)
    (F : TrialBand κ .d H) (G : TrialBand ν .k H) (H₀ : ℝ → ℝ) (w K : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 H), AdjacentSplit a H₀ w t →
    ∀ i j : Fin L, j.val = i.val + 1 → groupWeight H₀ w (fun l => a.X l 0) t i j = 0 →
      -K * (∫ z in (0:ℝ)..splitGap a w i j t,
        bandDensity F.X F.m F.φ t (a.X i t+w^5+z) +
        bandDensity G.X G.m G.φ t (a.X i t+w^5+z)) ≤ deriv (splitGap a w i j) t

private theorem split_gap_initial (hs : SharedSpeed a H₀ w) (hc : IsCutProfile H₀)
    (hw : 0 < w) (hT : H * √w ≤ 1/2) (ht : t ∈ Icc 0 H)
    {i j : Fin L} (hij : j.val = i.val+1)
    (he : groupWeight H₀ w (fun l => a.X l 0) t i j = 0) :
    w^4/2 ≤ a.X j 0 - a.X i 0 :=
  group_separation (X:=fun l => a.X l 0) hc hw hs.1 ht hT (by omega : i < j)
    (not_lt.mpr he.le) rfl

theorem SharedSpeed.split_adjacent [Fintype κ] [Fintype ν]
    (hs : SharedSpeed a H₀ w) (hc : IsCutProfile H₀)
    (hw : w ∈ Ioc (0:ℝ) (1/16)) (_hH : 0 ≤ H) (hT : H * √w ≤ 1/2)
    (hK : 0 ≤ K) (hsmall : 8*K*V ≤ 1/2)
    (hf : F.total H ≤ 2*V) (hg : G.total H ≤ 2*V)
    (hder : SplitDifferential a F G H₀ w K) :
    ∀ t ∈ Icc 0 H, ∀ i j : Fin L, j.val = i.val + 1 →
      (a.X j 0 - a.X i 0)/2 ≤ a.X j t - a.X i t := by
  let I := {p : Fin L × Fin L // p.2.val = p.1.val+1 ∧ w^4/2 ≤ a.X p.2 0 - a.X p.1 0}
  let d := fun p : I => splitGap a w p.val.1 p.val.2
  have hd (p : I) : ContinuousOn (d p) (Icc 0 H) :=
    ((a.lip p.val.2).continuousOn.sub (a.lip p.val.1).continuousOn).sub continuousOn_const
  have hp (p : I) : 0 < d p 0 := by
    unfold d splitGap
    linarith only [p.property.2,pow_pos hw.1 4,mul_le_mul_of_nonneg_left hw.2 (pow_nonneg hw.1.le 4)]
  have hpre (b : ℝ) (hb : b ∈ Icc 0 H) (hn : ∀ s ∈ Icc 0 b, ∀ p : I, 0 ≤ d p s) :
      ∀ p : I, d p 0/2 ≤ d p b := by
    have sub : Icc (0:ℝ) b ⊆ Icc 0 H := Icc_subset_Icc_right hb.2
    have ha (s : ℝ) (hst : s ∈ Icc 0 b) : AdjacentSplit a H₀ w s := by
      intro i j hij he
      have h := split_gap_initial hs hc hw.1 hT (sub hst) hij he
      exact sub_nonneg.mp (hn s hst ⟨(i,j),hij,h⟩)
    rintro ⟨⟨i,j⟩,hij,hij'⟩
    have hu : uIcc (0:ℝ) b ⊆ Icc 0 H := by rw [uIcc_of_le hb.1]; exact sub
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => 2*w^5) 0 b :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    have hac : AbsolutelyContinuousOnInterval (splitGap a w i j) 0 b :=
      ((((a.lip j).mono hu).absolutelyContinuousOnInterval).sub
        ((a.lip i).mono hu).absolutelyContinuousOnInterval).sub hconst
    apply split_first_prefix (r:=w^5) hb hK hsmall (a.lip i) (a.speed i) hf hg hac
      (hp ⟨(i,j),hij,hij'⟩)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hder,
      ae_restrict_of_ae_restrict_of_subset sub (hs.2.2 i j),
      ae_restrict_of_ae_restrict_of_subset sub (a.speed i),
      ae_restrict_of_ae_restrict_of_subset sub (a.speed j),
      ae_restrict_mem measurableSet_Icc] with s hde heq hi hj hmem
    intro hnn
    by_cases hpos : 0 < groupWeight H₀ w (fun l => a.X l 0) s i j
    · obtain ⟨u,_,hui⟩ := hi
      obtain ⟨v,_,hvj⟩ := hj
      have he := heq hpos
      rw [hui.deriv,hvj.deriv] at he
      have hz : deriv (splitGap a w i j) s = 0 := by
        have h := ((hvj.sub hui).sub_const (2*w^5)).deriv
        rw [he,sub_self] at h
        exact h
      rw [hz]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK)
        (intervalIntegral.integral_nonneg hnn fun z _ =>
          add_nonneg (F.density_nonneg s (sub hmem) _) (G.density_nonneg s (sub hmem) _))
    exact hde (ha s hmem) i j hij (group_cross_zero hc hw.1 hpos).1
  have hall := finite_gap_first d hd hp hpre
  intro s hmem i j hij
  by_cases hpos : 0 < groupWeight H₀ w (fun l => a.X l 0) s i j
  · have h₀ : a.X i 0 ≤ a.X j 0 := hs.1 (by omega : i ≤ j)
    linarith only [h₀,a.group_spacing hc hw.1 hmem hpos (hs.2.2 i j)]
  have h := split_gap_initial hs hc hw.1 hT hmem hij (group_cross_zero hc hw.1 hpos).1
  have he : splitGap a w i j 0/2 ≤ splitGap a w i j s := hall s hmem ⟨(i,j),hij,h⟩
  unfold splitGap at he
  linarith only [he,pow_pos hw.1 5]

theorem SharedSpeed.split_first [Fintype κ] [Fintype ν]
    (hs : SharedSpeed a H₀ w) (hc : IsCutProfile H₀)
    (hw : w ∈ Ioc (0:ℝ) (1/16)) (hH : 0 ≤ H) (hT : H * √w ≤ 1/2)
    (hK : 0 ≤ K) (hsmall : 8*K*V ≤ 1/2)
    (hf : F.total H ≤ 2*V) (hg : G.total H ≤ 2*V)
    (hder : SplitDifferential a F G H₀ w K) :
    (∀ t ∈ Icc 0 H, ∀ i j : Fin L, i ≤ j → (a.X j 0-a.X i 0)/2 ≤ a.X j t-a.X i t) ∧
    ∀ t ∈ Icc 0 H, ∀ i j, groupWeight H₀ w (fun k => a.X k 0) t i j = 0 →
      2*w^5 ≤ |a.X j t-a.X i t| := by
  have ha := hs.split_adjacent hc hw hH hT hK hsmall hf hg hder
  refine ⟨?_,fun t ht => hs.split_of_adjacent hc hw hT ht (fun i j hij _ => ha t ht i j hij)⟩
  intro t ht i j hij
  have hmono : Monotone (fun l => a.X l t - a.X l 0/2) := by
    cases L with
    | zero => exact Fin.elim0 i
    | succ L =>
      refine Fin.monotone_iff_le_succ.mpr fun k => ?_
      linarith only [ha t ht k.castSucc k.succ rfl]
  linarith only [hmono hij]

end Glass
