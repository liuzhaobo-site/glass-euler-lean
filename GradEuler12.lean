import GradLaw12

/-! Formula (6.11) in the original coordinates and the sign of its source
on the two boundary faces of the gradient rectangle. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Glass.GradLaw12

variable {γ ε : ℝ} {p : Space} {q v : Field} {S : ℝ → ℝ}

def L (γ ε : ℝ) (q : Field) (S : ℝ → ℝ) (z : Space) :=
  ε / acousticC γ (q z) (S z.2)

def P (q : Field) (z : Space) := exp (q z)

def G (γ ε : ℝ) (q v : Field) (S : ℝ → ℝ) := g (P q) v (L γ ε q S)

theorem speed_deriv (hg : 1 < γ) (ε : ℝ) {a b : ℝ → ℝ} {x u r : ℝ}
    (ha : HasDerivAt a u x) (hb : HasDerivAt b r x) :
    HasDerivAt (fun s => ε / acousticC γ (a s) (b s))
      ((ε / acousticC γ (a x) (b x)) * (beta γ*r - (1-alpha γ)*u)) x := by
  have hc : HasDerivAt (fun s => acousticC γ (a s) (b s))
      (acousticC γ (a x) (b x) * ((1-alpha γ)*u - beta γ*r)) x := by
    simp only [acousticC,cOut,zero_add]
    convert ((((ha.const_mul (1-alpha γ)).sub (hb.div_const (2*γ))).exp).const_mul (√γ)) using 1
    simp only [beta, Pi.sub_apply]
    ring
  have h₀ := (acousticC_pos hg (a x) (b x)).ne'
  convert (hasDerivAt_const x ε).fun_div hc h₀ using 1
  field_simp
  ring

theorem speed_diff (hg : 1 < γ) (ε : ℝ)
    (hq : DifferentiableAt ℝ q p) (hs : DifferentiableAt ℝ S p.2) :
    DifferentiableAt ℝ (L γ ε q S) p := by
  have hs' : DifferentiableAt ℝ (fun w : Space => S w.2) p :=
    hs.comp p differentiableAt_snd
  have hc : DifferentiableAt ℝ (fun w => acousticC γ (q w) (S w.2)) p := by
    simp only [acousticC,cOut,zero_add,div_eq_mul_inv]
    exact (((hq.const_mul (1-alpha γ)).sub (hs'.mul_const ((2*γ)⁻¹))).exp).const_mul (√γ)
  let C := fun w : Space => acousticC γ (q w) (S w.2)
  have hn : C p ≠ 0 := (acousticC_pos hg _ _).ne'
  have hc' : DifferentiableAt ℝ C p := hc
  unfold L
  simp only [div_eq_mul_inv]
  exact (hc'.inv hn).const_mul ε

theorem rewrite_source {a h s w l t x z u y : ℝ} (hp : 0 < w)
    (ht : t = w*u) (hx : w*y = -x)
    (ht' : z = l*(h*0 - (1-a)*u)) :
    (l*z - l*(h*s-(1-a)*y))*t =
      ((1-a)/(2*w)*(-x-l*t) - h/2*s)*((-x-(-l)*t)-(-x-l*t)) := by
  rw [ht,ht',← hx]
  field_simp
  ring

theorem gradient_evolution (hg : 1 < γ) (he : ε = -1 ∨ ε = 1)
    (hq : ContDiffAt ℝ 2 q p) (hv : ContDiffAt ℝ 2 v p)
    (ha : ∀ᶠ z in 𝓝 p, Tilt.AcousticAt γ q v S (z.2,z.1)) :
    let l := L γ ε q S
    let A := G γ ε q v S
    let B := G γ (-ε) q v S
    D ex A p + l p * D et A p = (l p * D et l p - D ex l p)*D et (P q) p ∧
    (l p * D et l p - D ex l p)*D et (P q) p =
      ((1-alpha γ)/(2*P q p)*A p - beta γ/2*deriv S p.2)*(B p-A p) := by
  intro l A B
  have hP : ContDiffAt ℝ 2 (P q) p := hq.exp
  have hs : DifferentiableAt ℝ S p.2 := ha.self_of_nhds.2.2.1
  have hq' := hq.differentiableAt (by norm_num)
  have hl : DifferentiableAt ℝ l p := speed_diff hg ε hq' hs
  have h₁ : ∀ᶠ z in 𝓝 p, D ex (P q) z = -D et v z := by
    filter_upwards [ha] with z hz
    have hd : DifferentiableAt ℝ (P q) z := hz.1.exp
    rw [← (dspace hd).deriv,← (dtime hz.2.1).deriv]
    exact hz.2.2.2.1
  have h₂ : ∀ᶠ z in 𝓝 p, D ex v z = -(l z * l z * D et (P q) z) := by
    filter_upwards [ha] with z hz
    have hd : DifferentiableAt ℝ (P q) z := hz.1.exp
    rw [← (dspace hz.2.1).deriv,← (dtime hd).deriv]
    have hz' : deriv (fun y => v (z.1,y)) z.2 =
        -deriv (fun t => P q (t,z.2)) z.1 / acousticC γ (q z) (S z.2)^2 := hz.2.2.2.2
    rw [hz']
    unfold l L
    rcases he with rfl | rfl <;> simp only [div_eq_mul_inv] <;> ring
  refine ⟨law hP hv hl h₁ h₂,?_⟩
  have hx : D ex l p = l p * (beta γ * deriv S p.2 - (1-alpha γ)*D ex q p) :=
    (dspace hl).unique (speed_deriv hg ε (dspace hq') hs.hasDerivAt)
  have ht : D et l p = l p * (beta γ * 0 - (1-alpha γ)*D et q p) :=
    (dtime hl).unique (speed_deriv hg ε (dtime hq') (hasDerivAt_const p.1 (S p.2)))
  have hp' := hP.differentiableAt (by norm_num)
  have ht' : D et (P q) p = P q p * D et q p := (dtime hp').unique (dtime hq').exp
  have hx' : P q p * D ex q p = -D et v p :=
    ((dspace hq').exp.unique (dspace hp')).trans h₁.self_of_nhds
  have hn : L γ (-ε) q S p = -l p := neg_div _ _
  unfold A B G g
  rw [hx,hn]
  exact rewrite_source (exp_pos _) ht' hx' ht

theorem inward (hg : 1 < γ) {m u w s r : ℝ} (hw : 0 < w) (hs : s ≤ 0)
    (hu : u ∈ Icc 0 m) (hr : r ∈ Icc 0 m) :
    let R := ((1-alpha γ)/(2*w)*u - beta γ/2*s)*(r-u)
    (u = 0 → 0 ≤ R) ∧ (u = m → R ≤ 0) := by
  intro R
  have hd : 0 ≤ 1-alpha γ := by linarith [(alpha_bounds hg).2]
  have hb := beta_pos hg
  have hc := sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ beta γ/2) hs).trans (mul_nonneg
    (div_nonneg hd (by positivity : 0 ≤ 2*w)) hu.1))
  exact ⟨fun h => mul_nonneg hc (sub_nonneg.mpr (h ▸ hr.1)),
    fun h => mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (h ▸ hr.2))⟩

end Glass.GradLaw12
