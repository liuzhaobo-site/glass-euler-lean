import Window12
import Paper.Sections.GroupPartial

/-! Recover the sharp left-column bound from the actual positive group.
Only a designated row can involve the full incoming d mass. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ : ℝ → ℝ} {Q : JointBook (Fin L) κ ν}
    {Tad : Fin L → κ → GasMatrix} {Tak : Fin L → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}

def groupMass (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ) (w t : ℝ) (l : Fin L) :=
  activeMass (groupWeight H₀ w (fun i => a.X i 0) t) (fun i => a.m i t) l

theorem group_column (hg : 1 < γ) (hc : IsCutProfile H₀) (hw : 0 < meshWidth 0 N)
    (ht : t ∈ Icc 0 H) (hmt : bandsMass F.a F.d F.k t ≤ 2*V)
    (hctrl : ColumnControl γ V (stateMatrix γ (reference γ) 0 0)
      (fun x => stateMatrix γ (F.U t x))) (l : Fin L) (S : Finset κ) :
    let g := groupMass F.a H₀ (meshWidth 0 N) t l
    g ∈ Icc (0:ℝ) (2*V) ∧ meshColumns γ F H₀ S t (la l) 2 2 ≤ 4*shockCoeff γ*g^2 := by
  have ha : (∑ j, F.a.m j t) ≤ 2*V := by
    have h := F.a.label_total ht
    simp only [TrialBand.label_mass] at h
    unfold bandsMass at hmt
    linarith only [h,hmt,F.d.nonneg_total ht,F.k.nonneg_total ht]
  have hm := fun l => F.a.pos l t ht
  have his := bandsShape_spec F.a F.d F.k t
  have h := group_mass_column hg hc hw (fun x => stateMatrix γ (F.U t x)) 0
    (fun l => F.a.X l 0) (fun l => F.a.m l t) t l
    (fun j x => F.a.φ j (x-F.a.X j t)) hm ha
    (fun j => (his (la j)).1) (fun j => (his (la j)).2.1) (fun j => (his (la j)).2.2)
  dsimp only at h
  rw [full_principal hg] at h
  refine ⟨⟨?_,(group_class_mass_le H₀ _ _ t l hm).trans ha⟩,(hctrl h).2.2.1.2⟩
  rw [groupMass,group_class_mass]
  exact Finset.sum_nonneg fun j _ => hm _

private theorem distribute {u c g A B e d f m ψ v K : ℝ}
    (hg : 1 < γ) (hu : 0 ≤ u) (hV : 0 ≤ V) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hψ : 0 ≤ ψ) (hv : 0 ≤ v) (_hm : 0 ≤ m)
    (hh : g ∈ Icc 0 (2*V)) (hc : c ≤ 4*shockCoeff γ*g^2) (hG : u*g ≤ A)
    (he : e = 0 ∨ e = 1) (hd : -(8*shockCoeff γ*V^2) ≤ d)
    (hD : e = 1 → u*m ≤ B)
    (hf : f ∈ Icc 0 (K*(m*ψ)*v)) :
    u*((c-e*d)*f) ≤
      8*shockCoeff γ*K*(V*A*((m*ψ)*v)+V^2*((B*ψ)*v)) := by
  have hγ := shockCoeff_pos hg
  have hcf : u*c ≤ 8*shockCoeff γ*V*A := by
    refine (mul_le_mul_of_nonneg_left hc hu).trans ?_
    rw [show u*(4*shockCoeff γ*g^2) = 4*shockCoeff γ*g*(u*g) by ring]
    have hp := hh.1
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hh.2 (by positivity : 0 ≤ 4*shockCoeff γ))
      hG (by positivity) (by positivity)).trans_eq (by ring)
  have hleft := mul_le_mul hcf hf.2 hf.1 (by positivity)
  have hright : u*(-(e*d)*f) ≤ u*(e*(8*shockCoeff γ*V^2)*(K*(m*ψ)*v)) := by
    have he₀ : 0 ≤ e := by rcases he with rfl|rfl <;> norm_num
    apply mul_le_mul_of_nonneg_left _ hu
    refine mul_le_mul ?_ hf.2 hf.1 (by positivity)
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le.mp hd) he₀
  have h' : u*e*m ≤ B := by
    rcases he with h|h
    · simpa [h] using hB
    simpa [h] using hD h
  have h₂ := mul_le_mul_of_nonneg_right h'
    (by positivity : 0 ≤ 8*shockCoeff γ*K*V^2*ψ*v)
  linarith only [hleft,hright,h₂]

theorem weighted_ad (hw : 0 < meshWidth 0 N) (hg : 1 < γ) (hc : IsCutProfile H₀) (hT : 0 < T)
    (ht : t ∈ Icc 0 H) (hv : V ∈ Icc (0:ℝ) (1/4))
    (hmt : bandsMass F.a F.d F.k t ≤ 2*V)
    (hm : BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R)
    (hcontrol : ColumnControl γ V (stateMatrix γ (reference γ) 0 0)
      (fun x => stateMatrix γ (F.U t x)))
    (hr : Q.JointRules (stateMatrix γ (reference γ) 0 0) T (F.a.labelDensity t x)
      (F.d.labelDensity t x) (F.k.labelDensity t x) (meshColumns γ F H₀ S t) Tad Tak Tkd)
    (hn : issued Q ≠ 0 → ∀ i ∈ S, Q.w i = 0)
    (hbr : ∀ l i, Tad l i = 0 ∨ Tad l i = runMixB γ F t x (la l) (ld i))
    (l i) {u A B : ℝ} (hu : 0 ≤ u) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hG : Q.yad l i ≠ 0 → u * groupMass F.a H₀ (meshWidth 0 N) t l ≤ A)
    (hD : Q.yad l i ≠ 0 → Q.D l i = 1 → u*F.a.m l t ≤ B) :
    u*|Q.yad l i| ≤
      8*shockCoeff γ*(2*T/(stateMatrix γ (reference γ) 0 0))*
       (V*A*(F.a.labelDensity t x l*F.d.labelDensity t x i)+
        V^2*(B*F.a.φ l (x-F.a.X l t)*F.d.labelDensity t x i)) := by
  let h := stateMatrix γ (reference γ) 0 0
  let Z := fun x => stateMatrix γ (F.U t x)
  let M := meshColumns γ F H₀ S t
  have hh : 0 < h := exp_pos _
  have ha := F.a.density_pos ht x
  have hd := F.d.density_pos ht x
  have hk := F.k.density_pos ht x
  have had : 0 ≤ Q.ad l i := by
    simpa using (hr.ad l i).signed (Or.inl rfl) (ha l) (hd i)
  have hb := ((hr.ad l i).share (Or.inl rfl) (ha l) (hd i) rfl (Or.inl rfl)).bound
    hh hT.le (ha l) (hd i)
  by_cases hzero : Q.yad l i = 0
  · rw [hzero,abs_zero,mul_zero]
    have hl₀ := ha l
    have hi₀ := hd i
    have hf₀ := F.a.nonneg l (x-F.a.X l t)
    have hv₀ := hv.1
    have hγ := shockCoeff_pos hg
    change 0 ≤ 8*shockCoeff γ*(2*T/h)*_
    positivity
  have hz : Q.ad l i ≠ 0 := by
    intro hz
    apply hzero
    rcases hr.ad l i with ⟨_,hy,_⟩ | ⟨_,hA',hs,he⟩
    · exact hy
    have hy := (hs.coefficients he hh hA' (ha l) (hd i) (Or.inl rfl)).2.2
    rw [hz,abs_zero,mul_zero] at hy
    exact abs_nonpos_iff.mp hy
  have hp := hn ((lt_of_lt_of_le (lt_of_le_of_ne had (Ne.symm hz))
    (one_ad_le hr ha hd hk l i)).ne')
  have hs : SliceColumns F.a F.d F.k (Q.register l) γ t Z M := by
    refine ⟨hr.weights.full.2,hr.flag,groupWeight H₀ (meshWidth 0 N)
      (fun i => F.a.X i 0) t,?_,?_,?_,fun _ => rfl⟩
    · intro l m
      unfold groupWeight cutArray
      split
      · exact right_mem_Icc.mpr zero_le_one
      · exact cutWeight_range hc _ _ _
    · intro l
      simp only [M,meshColumns,la,Sum.elim_inl,Z]
      congr 1
    · intro j
      by_cases hj : j ∈ S
      · right
        exact ⟨hp j hj,by simp [M,Z,meshColumns,ld,hj]⟩
      · left
        simp [M,Z,meshColumns,ld,hj]
  have hcol := hs.columns hg ht hmt
  obtain ⟨a,hl⟩ := hcol.left l
  obtain ⟨n,hi⟩ := hcol.input hg i
  have hstat : MassColumn γ V Z 0 (-1) 0 (-1) (-1) (M (lk Q.dest)) := hcol.stationary _
  have hout : MassColumn γ V Z (-1) 0 (-1) 0 0 (sumColumn M Q.send) := hcol.out
  have hadcol : AdColumns h (M (la l)) (sumColumn M Q.send) (M (ld i)) (M (lk Q.dest)) (Tad l i) := by
    rcases hbr l i with he|he
    · rw [he]
      exact ⟨rfl,γ,V,a,n,Z,hg,hcontrol,hl,hout,hi,hstat⟩
    · rw [he]
      exact AdColumns.of_fields hg hcontrol hl hout hi hstat _ _ _
        (hm.left t ht l).2 (hm.right t ht i).2
  have he : Q.ad l i • rowColumn (Q.D l i) (M (la l)) (sumColumn M Q.send) (M (ld i)) +
      Q.yad l i • M (lk Q.dest) = Tad l i := (hr.ad l i).row_eq
  have hy := hadcol.gain he (hr.flag l i) had
  have hid : Q.yad l i = (M (la l) 2 2 - Q.D l i * M (ld i) 2 2) * Q.ad l i := by
    have h₁ := (congrArg (fun N : GasMatrix => N 2 2) he).trans hadcol.1
    have hk : M (lk Q.dest) 2 2 = -1 := le_antisymm
      (hcontrol hstat).2.2.1.2 (hcontrol hstat).2.2.1.1
    have ho : sumColumn M Q.send 2 2 = 0 := hcol.out_entropy hcontrol
    simp only [rowColumn,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,hk,ho,mul_zero,add_zero] at h₁
    linarith only [h₁]
  have hsmall : 2*V ≤ 1/2 := by linarith [hv.2]
  have hin := (hi.quadratic hg hv.1 hsmall rfl).1.trans (hcontrol hi).2.2.1.1
  obtain ⟨hg₁,hg₂⟩ := group_column hg hc hw ht hmt hcontrol l S
  rw [abs_of_nonneg hy,hid]
  exact distribute hg hu hv.1 (by positivity : 0 ≤ 2*T/h) hA hB
    (F.a.nonneg l _) (hd i) (F.a.pos l t ht) hg₁ hg₂ (hG hzero) (hr.flag l i) hin
    (hD hzero) ⟨had,(le_abs_self _).trans hb⟩

end Glass.Reverse12.Weighted
