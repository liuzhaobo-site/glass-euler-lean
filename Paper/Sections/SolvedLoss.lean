import Paper.Sections.FullRow
import Paper.Sections.LabelLoss

/-! (7.6) to the loss estimate in §8.1. The coefficients of each realized
row are recovered by uniqueness. Only participant locations are needed
at the label under consideration. -/
noncomputable section
namespace Glass

def LossKind.sign : LossKind → ℝ
  | .ad | .ak => 1
  | .kd => -1

variable {h A B D q p f y m φ : ℝ} {L O I S T : GasMatrix}

theorem RowSolved.coefficients {σ : ℝ}
    (hs : RowSolved h A B σ q p D L O I S T)
    (he : f • rowColumn D L O I + y • S = T)
    (hh : 0 < h) (ha : 0 < A) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hσ : σ = 1 ∨ σ = -1) :
    0 ≤ σ*f ∧ |f| ≤ 2*B/h*q*p ∧ |y| ≤ 18*h*|f| := by
  obtain ⟨F,Y,_,hu,hl,hr,hy,_⟩ := hs
  obtain ⟨rfl,rfl⟩ := hu f y he
  have hn : 0 ≤ σ*f := le_trans (by positivity) hl
  have hs' : |σ| = 1 := by rcases hσ with rfl|rfl <;> norm_num
  rw [← abs_of_nonneg hn,abs_mul,hs',one_mul] at hr
  exact ⟨hn,hr.trans_eq (by ring),hy⟩

/-- Column data for the first row. The zero-jump case also encodes an
ordinary d input, without requiring that input to be principal. -/
def AdColumns (h : ℝ) (L O I S T : GasMatrix) : Prop :=
    T 2 2 = 0 ∧ ∃ (γ V a n : ℝ) (Z : ℝ → GasMatrix), 1 < γ ∧
      ColumnControl γ V h Z ∧
      MassColumn γ V Z 1 0 (-1) 0 (4*shockCoeff γ*a^2) L ∧
      MassColumn γ V Z (-1) 0 (-1) 0 0 O ∧
      MassColumn γ V Z (-1) 0 (-1) (-deriv (jump γ) n) (-deriv (jump γ) n) I ∧
      MassColumn γ V Z 0 (-1) 0 (-1) (-1) S

theorem MassColumn.zero_jump {γ V : ℝ} {Z : ℝ → GasMatrix}
    (hi : MassColumn γ V Z (-1) 0 (-1) 0 0 I) (hg : 1 < γ) :
    MassColumn γ V Z (-1) 0 (-1) (-deriv (jump γ) 0) (-deriv (jump γ) 0) I := by
  simpa [(jump_deriv hg 0).deriv] using hi

theorem AdColumns.of_fields {ι : Type*} {γ V a n x z : ℝ} {Z : ℝ → GasMatrix}
    (hg : 1 < γ) (hc : ColumnControl γ V h Z)
    (hl : MassColumn γ V Z 1 0 (-1) 0 (4*shockCoeff γ*a^2) L)
    (ho : MassColumn γ V Z (-1) 0 (-1) 0 0 O)
    (hi : MassColumn γ V Z (-1) 0 (-1) (-deriv (jump γ) n) (-deriv (jump γ) n) I)
    (hs : MassColumn γ V Z 0 (-1) 0 (-1) (-1) S)
    (w : ℝ) (u v : ι → ℝ) {F : ι → GasMatrix} {l i : ι}
    (ha : F l = shockField γ (-1) x) (hd : F i = shockField γ 1 z) :
    AdColumns h L O I S (mixB w u v F l i) := by
  refine ⟨?_,γ,V,a,n,Z,hg,hc,hl,ho,hi,hs⟩
  have he : gasBracket (F l) (F i) = triLie 0 (bracketThird (F l) (F i)) 0 := by
    rw [ha,hd]
    exact (bracket_third_fields γ x z).1
  rw [mixB_third w u v he]
  rfl

theorem AdColumns.gain (hc : AdColumns h L O I S T)
    (he : f • rowColumn D L O I + y • S = T)
    (hD : D = 0 ∨ D = 1) (hf : 0 ≤ f) : 0 ≤ y := by
  obtain ⟨ht,γ,V,a,n,Z,hg,hc,hl,ho,hi,hs⟩ := hc
  have hx : crossingEq (rowColumn D L O I 0 1) (S 0 1)
      (rowColumn D L O I 2 2) (S 2 2) (T 0 1) 0 f y := by
    constructor
    · simpa [mul_comm] using congrArg (fun M : GasMatrix => M 0 1) he
    · simpa [mul_comm] using (congrArg (fun M : GasMatrix => M 2 2) he).trans ht
  obtain ⟨eq,h₀,_⟩ := hc.designated hl ho hi hs hf hx
  have hj : 0 ≤ deriv (jump γ) n := (jump_strictMono hg).monotone.deriv_nonneg
  have hd : 0 ≤ D := by rcases hD with rfl|rfl <;> norm_num
  rw [eq]
  exact add_nonneg h₀ (mul_nonneg (mul_nonneg hd hj) hf)

/-- The actual split laws and the positions where a noncompensating
label may be charged. No sign or size bound on f,y is required. -/
structure LossRow.Routing {ι : Type*} [Fintype ι]
    (R : LossRow ι) (m φ : ℝ) (l : ι) : Prop where
  splitA : SplitLaw R.a
  splitB : SplitLaw R.b
  splitC : SplitLaw R.c
  splitD : SplitLaw R.d
  qnonneg : 0 ≤ R.q
  pnonneg : 0 ≤ R.p
  ad : R.kind = .ad → (R.D = 0 ∨ R.D = 1) ∧
    (R.D = 1 → 0 < R.c l → R.p = max m 0 * φ)
  ak : R.kind = .ak → R.D = 0 ∧ (0 < R.d l → R.p = max m 0 * φ)
  kd : R.kind = .kd → R.D = 0 ∧ R.a l = 0 ∧
    (0 < R.d l → R.q = max m 0 * φ) ∧ (0 < R.b l → R.p = max m 0 * φ)

theorem solved_loss {ι : Type*} [Fintype ι] {R : LossRow ι} {l : ι}
    (hh : 0 < h) (ha : 0 < A) (hr : R.Routing m φ l)
    (hs : RowSolved h A B R.kind.sign R.q R.p R.D L O I S T)
    (he : R.f • rowColumn R.D L O I + R.y • S = T)
    (hc : R.kind = .ad → AdColumns h L O I S T) :
    R.Inputs h (2*B/h) m φ l := by
  have hσ : R.kind.sign = 1 ∨ R.kind.sign = -1 := by
    cases R.kind <;> simp [LossKind.sign]
  obtain ⟨hn,hf,hy⟩ := hs.coefficients he hh ha hr.qnonneg hr.pnonneg hσ
  refine ⟨hr.splitA,hr.splitB,hr.splitC,hr.splitD,hr.qnonneg,hr.pnonneg,hf,hy,?_,?_,?_,?_,?_⟩
  · intro e
    have h₀ : 0 ≤ R.f := by simpa [e,LossKind.sign] using hn
    exact ⟨(hr.ad e).1,h₀,(hc e).gain he (hr.ad e).1 h₀⟩
  · intro e
    exact ⟨(hr.ak e).1,by simpa [e,LossKind.sign] using hn⟩
  · intro e
    exact ⟨(hr.kd e).1,by simpa [e,LossKind.sign] using hn,(hr.kd e).2.1⟩
  · intro hl
    cases e : R.kind with
    | ad | ak => simp [LossRow.leftLoss,e] at hl
    | kd =>
      simp only [LossRow.leftLoss,e] at hl
      exact (hr.kd e).2.2.1 (pos_of_mul_pos_right hl (by positivity))
  · intro hl
    cases e : R.kind with
    | ad =>
      simp only [LossRow.rightLoss,e] at hl
      rcases (hr.ad e).1 with hD|hD
      · simp [hD] at hl
      · exact (hr.ad e).2 hD (by simpa [hD] using hl)
    | ak =>
      simp only [LossRow.rightLoss,e] at hl
      exact (hr.ak e).2 (pos_of_mul_pos_right hl (by positivity))
    | kd =>
      simp only [LossRow.rightLoss,e] at hl
      exact (hr.kd e).2.2.2 hl

section Atoms
variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- The first acoustic slot is l (the compensator in the last row);
the d input is i, the stationary label r. The outgoing split w can be
the launch weights in the first two rows and is concentrated at i in
the last one. -/
def LossRow.ofAtoms (k : LossKind) (l i r : ι) (w : ι → ℝ) (D q p f y : ℝ) : LossRow ι :=
  ⟨k,atomSplit l,w,atomSplit i,atomSplit r,D,q,p,f,y⟩

omit [Fintype ι] in
private theorem atom_pos_eq {i u : ι} (h : 0 < atomSplit i u) : i = u := by
  by_contra he
  simp [atomSplit,he] at h

theorem LossRow.routing_atoms {k : LossKind} {l i r u : ι} {w : ι → ℝ}
    (hw : SplitLaw w) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (had : k = .ad → (D = 0 ∨ D = 1) ∧ (D = 1 → i = u → p = max m 0 * φ))
    (hak : k = .ak → D = 0 ∧ (r = u → p = max m 0 * φ))
    (hkd : k = .kd → D = 0 ∧ l ≠ u ∧ w = atomSplit i ∧
      (r = u → q = max m 0 * φ) ∧ (i = u → p = max m 0 * φ)) :
    (LossRow.ofAtoms k l i r w D q p f y).Routing m φ u := by
  refine ⟨(atom_full l).law,hw,(atom_full i).law,(atom_full r).law,hq,hp,?_,?_,?_⟩
  · intro e
    exact ⟨(had e).1,fun hd h => (had e).2 hd (atom_pos_eq h)⟩
  · intro e
    exact ⟨(hak e).1,fun h => (hak e).2 (atom_pos_eq h)⟩
  · intro e
    obtain ⟨hd,hne,he,hl,hr⟩ := hkd e
    refine ⟨hd,by simp [LossRow.ofAtoms,atomSplit,hne],fun h => hl (atom_pos_eq h),?_⟩
    change 0 < w u → _
    rw [he]
    exact fun h => hr (atom_pos_eq h)

end Atoms
end Glass
