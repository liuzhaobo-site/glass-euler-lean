import Paper.Sections.BeforeEntry
import Paper.Sections.InsideGroup
import Paper.Sections.LateCross
import Paper.Sections.BookQuadratic

/-! §9.1. At an entered label, the designated part of (7.7) can
only see targets from the specified generation onward. -/
noncomputable section
open Set Real
open scoped Classical
namespace Glass

variable {H γ c b t x : ℝ} {H₀ : ℝ → ℝ} {L : ℕ}
    {κ ν : Type} [Fintype κ] [Fintype ν] {N n : ℕ}
    {J : Finset (Fin L)} {tag : CellTag (Fin L) N n}
    {F : MeshRun (Fin L) κ ν N n H} {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
    {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
    {y : ν → ℝ} {O S : Finset κ} [Nonempty (↥S)] {φ : ℝ → ℝ}
    {k j : Fin (n+1)} {l : Fin L} {d : κ}

/-- The flag given by the table of designated pairs. -/
def assignedFlag (tag : CellTag (Fin L) N n) (i : Fin (n+1) → Fin (10*N) → κ)
    (l : Fin L) (d : κ) : ℝ :=
  if ∃ k u, tag k u = l ∧ i k u = d then 1 else 0

theorem lateSet_mem {ι : Type} (f : CellTag ι N n) {j : ℕ} {k : Fin (n+1)}
    (h : j ≤ k.val) (u : Fin (10*N)) : f k u ∈ lateSet f j :=
  Finset.mem_image.mpr ⟨(k,u),Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,Finset.mem_univ _⟩,rfl⟩

theorem AllPass.zero_early_density (ha : AllPass γ J tag W F r i y O φ)
    (hi : F.Seeded J z tag) (hz : F.update J c b = z)
    (hp : PrincipalTable F i S) (hc : IsCutProfile H₀)
    (hkj : k < j) (u : Fin (10*N)) (ht : t ∈ Icc 0 H)
    (hsep : ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
      (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t)
    (hin : Entered (groupWeight H₀ (meshWidth 0 N) (fun l => F.a.X l 0))
      (waveInside (fun v : S => F.d.X v) H j.val F.a.X) (tag k u) t) (x : ℝ) :
    F.a.labelDensity t x (tag k u) * F.d.labelDensity t x (i k u) = 0 := by
  have sys := wave_entry_system (D := fun v : S => F.d.X v) (K := fun v : S => F.d.A v)
    (j := j.val) (ht.1.trans ht.2) hc ha.mesh.small.1 (fun v => F.d.lip v)
    (fun v => (ha.mesh.right v).1) F.a.lip (fun l => (ha.mesh.left l).1)
  have hend := sys.entered_later ht (right_mem_Icc.mpr sys.nonneg) ht.2 hin
  have hfirst := (sys.first_least ht hin).2 ⟨ht,hin⟩
  have hzero : F.a.φ (tag k u) (x-F.a.X (tag k u) t) *
      F.d.φ (i k u) (x-F.d.X (i k u) t) = 0 := by
    by_contra h
    exact (ha.overlap_before_entry hi hz hp hc hkj u ht h
      (fun v => hsep v ⟨i k u,hp.principal k u⟩) hend).not_ge hfirst
  rw [TrialBand.labelDensity, TrialBand.labelDensity, mul_mul_mul_comm, hzero, mul_zero]

/-- The one-sided flag condition permits omitted rows. It excludes
marking pairs absent from the original table as designated. -/
theorem AllPass.designated_density (ha : AllPass γ J tag W F r i y O φ)
    (hi : F.Seeded J z tag) (hz : F.update J c b = z)
    (hp : PrincipalTable F i S) (hc : IsCutProfile H₀) (ht : t ∈ Icc 0 H)
    (hsep : ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
      (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t)
    (hin : Entered (groupWeight H₀ (meshWidth 0 N) (fun l => F.a.X l 0))
      (waveInside (fun v : S => F.d.X v) H j.val F.a.X) l t)
    (hflag : (F.P t x).D l d ≤ assignedFlag tag i l d) :
    (F.P t x).D l d * (F.a.labelDensity t x l * F.d.labelDensity t x d) ≤
      (if l ∈ lateSet tag j.val then F.a.labelDensity t x l else 0) * F.d.labelDensity t x d := by
  refine (mul_le_mul_of_nonneg_right hflag (mul_nonneg (F.a.density_pos ht x l)
    (F.d.density_pos ht x d))).trans ?_
  unfold assignedFlag
  split
  · rename_i h
    obtain ⟨k,u,rfl,rfl⟩ := h
    rw [one_mul]
    rcases le_or_gt j k with hk|hk
    · have hmem : tag k u ∈ lateSet tag j.val := lateSet_mem tag (k := k) hk u
      rw [ite_eq_left hmem]
    · rw [ha.zero_early_density hi hz hp hc hk u ht hsep hin x]
      exact mul_nonneg (ite_nonneg (F.a.density_pos ht x _) le_rfl) (F.d.density_pos ht x _)
  · rw [zero_mul]
    exact mul_nonneg (ite_nonneg (F.a.density_pos ht x _) le_rfl) (F.d.density_pos ht x _)

variable {h δ A B scale V : ℝ} {Z : ℝ → GasMatrix}
    {v Rv : Labels (Fin L) κ ν → ℝ} {R M : Labels (Fin L) κ ν → GasMatrix}
    {U : Fin L → ν → GasMatrix} {Tad : Fin L → κ → GasMatrix}
    {Tak : Fin L → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    {adOn : Fin L → κ → Prop} {akOn : Fin L → ν → Prop} {kdOn : ν → κ → Prop}

theorem AllPass.inside_designated (ha : AllPass γ J tag W F r i y O φ)
    (hi : F.Seeded J z tag) (hz : F.update J c b = z)
    (hp : PrincipalTable F i S) (hc : IsCutProfile H₀) (ht : t ∈ Icc 0 H)
    (hsep : ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
      (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t)
    (hin : Entered (groupWeight H₀ (meshWidth 0 N) (fun l => F.a.X l 0))
      (waveInside (fun v : S => F.d.X v) H j.val F.a.X) l t)
    (hflag : (F.P t x).D l d ≤ assignedFlag tag i l d)
    (hg : 1 < γ) (hh : 0 < h) (hB : 0 ≤ B) (hv : 0 ≤ V) (hsmall : 2*V ≤ 1/2)
    (hr : (F.P t x).Rules h B (F.a.labelDensity t x) (F.d.labelDensity t x)
      (F.k.labelDensity t x) M Tad Tak Tkd)
    {md : ℝ} (hd : MassColumn γ V Z (-1) 0 (-1)
      (-deriv (jump γ) md) (-deriv (jump γ) md) (M (ld d))) :
    0 ≤ (F.P t x).D l d * deriv (jump γ) md * (F.P t x).ad l d ∧
    (F.P t x).D l d * deriv (jump γ) md * (F.P t x).ad l d ≤
      8*shockCoeff γ*V^2 * (2*B/h *
        ((if l ∈ lateSet tag j.val then F.a.labelDensity t x l else 0) * F.d.labelDensity t x d)) := by
  have hder : deriv (jump γ) md ≤ 8*shockCoeff γ*V^2 :=
    neg_le_neg_iff.mp (hd.quadratic hg hv hsmall rfl).1
  have hqa := F.a.density_pos ht x l
  have hqd := F.d.density_pos ht x d
  have hD : 0 ≤ (F.P t x).D l d := by rcases hr.flag l d with e|e <;> norm_num [e]
  have hf : 0 ≤ (F.P t x).ad l d := by
    simpa only [one_mul] using (hr.ad l d).signed (Or.inl rfl) hqa hqd
  have hf' : (F.P t x).ad l d ≤ 2*B/h * (F.a.labelDensity t x l * F.d.labelDensity t x d) := by
    simpa only [one_mul] using ((hr.ad l d).upper_coefficients hh hB hqa hqd).1
  have hDa := ha.designated_density hi hz hp hc ht hsep hin hflag
  have hγ := shockCoeff_pos hg
  refine ⟨mul_nonneg (mul_nonneg hD (jump_strictMono hg).monotone.deriv_nonneg) hf,?_⟩
  calc
    _ = deriv (jump γ) md * ((F.P t x).D l d * (F.P t x).ad l d) := by ring
    _ ≤ _ := mul_le_mul hder (mul_le_mul_of_nonneg_left hf' hD) (mul_nonneg hD hf) (by positivity)
    _ = 8*shockCoeff γ*V^2 * (2*B/h * ((F.P t x).D l d *
        (F.a.labelDensity t x l * F.d.labelDensity t x d))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDa (by positivity)) (by positivity)

/-- The two terms in the stationary birth estimate, with the true
pointwise AD solution and the current entry-group mass bound. -/
theorem AllPass.inside_yad (ha : AllPass γ J tag W F r i y O φ)
    (hi : F.Seeded J z tag) (hz : F.update J c b = z)
    (hp : PrincipalTable F i S) (hc : IsCutProfile H₀) (ht : t ∈ Icc 0 H)
    (hsep : ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
      (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t)
    (hin : Entered (groupWeight H₀ (meshWidth 0 N) (fun l => F.a.X l 0))
      (waveInside (fun v : S => F.d.X v) H j.val F.a.X) l t)
    (hflag : (F.P t x).D l d ≤ assignedFlag tag i l d)
    (hg : 1 < γ) (hh : 0 < h) (hB : 0 ≤ B) (hv : 0 ≤ V) (hsmall : 2*V ≤ 1/2)
    (hrow : RowParameters γ h δ A B)
    (hm : ∀ l s t, s ∈ Icc 0 H → t ∈ Icc 0 H → s ≤ t → F.a.m l t ≤ 2*F.a.m l s)
    (hat : F.a.total t ≤ 2*V)
    (G : (F.P t x).Geometry γ h δ scale V Z (fun e => bandsQ F.a F.d F.k t e x) Rv R M)
    (E : (F.P t x).Equations γ scale (fun e => bandsQ F.a F.d F.k t e x)
      v R M U Tad Tak Tkd adOn akOn kdOn)
    (C : (F.P t x).Columns γ V Z M)
    (hl : ∀ l, M (la l) = principalColumn γ (-1) Z
      (groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0) t) (fun i => F.a.m i t)
      (fun i x => F.a.φ i (x-F.a.X i t)) l) :
    0 ≤ (F.P t x).yad l d ∧
    (F.P t x).yad l d ≤
      16*shockCoeff γ * entrySquare (fun u : S => F.d.X u) F.a H₀ (meshWidth 0 N) j.val *
        (2*B/h * (F.a.labelDensity t x l * F.d.labelDensity t x d)) +
      8*shockCoeff γ*V^2 * (2*B/h *
        ((if l ∈ lateSet tag j.val then F.a.labelDensity t x l else 0) * F.d.labelDensity t x d)) := by
  have sys := wave_entry_system (D := fun v : S => F.d.X v) (K := fun v : S => F.d.A v)
    (j := j.val) (ht.1.trans ht.2) hc ha.mesh.small.1 (fun v => F.d.lip v)
    (fun v => (ha.mesh.right v).1) F.a.lip (fun l => (ha.mesh.left l).1)
  choose md hmd using C.input hg
  choose m hcol using C.left
  have hr := (hrow _ m md G E C hcol hmd).1
  obtain ⟨hy,hlo,_,hup⟩ := hrow.inside_ad hg hh hB hc ha.mesh.small.1 sys hm ht hin
    hat G E C hl md hmd d
  obtain ⟨hdlo,hdup⟩ := ha.inside_designated hi hz hp hc ht hsep hin hflag
    hg hh hB hv hsmall hr (hmd d)
  rw [hy,add_mul]
  exact ⟨add_nonneg hlo hdlo,add_le_add hup hdup⟩

end Glass
