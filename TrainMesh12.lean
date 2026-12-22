import StartRow12

/-! §5, (5.2). Each prescribed jump is a separate exact Riemann problem.
Coordinates here are translated by +3. Tied starting points are allowed in
the physical row, before the arbitrarily small strict separation. -/
noncomputable section
open Set Filter MeasureTheory Real Metric
open scoped Topology
namespace Glass.TrainMesh12
open New12 Initial12 Evolution12 Interaction12 StartRow12 Respeed12 Refine12 Thin12
variable {γ D δ ε b c u v L w x y d : ℝ} {K : Set Point} {n : ℕ}

def T (γ q : ℝ) : Point := (q,q,entropy γ (reference γ))
def cost (a : Point) := |a.1| + |a.2.2| + |a.2.1|
def error (a : Point) (d : ℝ) := |a.1| + |a.2.1| + |a.2.2-d|

private theorem lin (hg : 1 < γ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {V u v : ℝ} {a : Point},
    |u| ≤ V → ‖a‖ ≤ V → V ≤ 1 → fanEnd γ (T γ u) a = T γ v →
    error a (v-u) ≤ 3*A*V*‖a‖ := by
  let z := (base γ,(0:Point))
  let F := Function.uncurry (fanEnd γ)
  have hf : ContDiff ℝ 2 F := fanEnd_smooth hg
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (by decide)
  obtain ⟨B,hB⟩ := hd.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall z 1) (isCompact_closedBall _ _)
  refine ⟨(B:ℝ)+1,by positivity,?_⟩
  intro V u v a hu ha hV he
  have hx : (T γ u,(0:Point)) ∈ closedBall z V := by
    simp only [mem_closedBall,z,T,base,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero]
    exact max_le (max_le hu (max_le hu ((norm_nonneg _).trans ha))) ((norm_nonneg _).trans ha)
  have hy : (T γ u,a) ∈ closedBall z V := by
    rw [mem_closedBall,Prod.dist_eq,show z.2 = 0 from rfl,dist_zero_right]
    exact max_le ((le_max_left _ _).trans (mem_closedBall.mp hx)) ha
  have bound (p) (hp : p ∈ closedBall z V) :
      ‖fderiv ℝ F p - fderiv ℝ F z‖ ≤ ((B:ℝ)+1) * V := by
    have ht := hB.dist_le_mul p (closedBall_subset_closedBall hV hp)
      z (mem_closedBall_self zero_le_one)
    rw [dist_eq_norm_sub] at ht
    exact ht.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (mem_closedBall.mp hp) dist_nonneg (by positivity))
  have h := (convex_closedBall z V).norm_image_sub_le_of_norm_fderiv_le'
    (fun p _ => hf.differentiable (by decide) p) bound hx hy
  have hD : fderiv ℝ F z (0,a) = fderiv ℝ (fanEnd γ (base γ)) 0 a := by
    have hJ := (hasFDerivAt_const (𝕜 := ℝ) (base γ) (0:Point)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (0:Point))
    have hc := (hf.differentiable (by decide) z).hasFDerivAt.comp (0:Point) hJ
    rw [show fderiv ℝ (fanEnd γ (base γ)) 0 = _ from hc.fderiv]
    rfl
  have hp : pressure γ (reference γ) = 1 :=
    pressure_conserved hg (w := triple γ 0 1) (one_pos.trans hg)
  have hr := acousticC_reference hg
  rw [hp,log_one] at hr
  rw [show (T γ u,a) - (T γ u,(0:Point)) = (0,a) from
      Prod.ext (sub_self _) (sub_zero _), hD,fanEnd_deriv hg,
      show ‖((0:Point),a)‖ = ‖a‖ by rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]] at h
  simp only [F,Function.uncurry_apply_pair,he,fanEnd_zero hg] at h
  simp only [base,T,hr,exp_zero,div_one,one_mul,
    Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,sub_self,zero_sub,abs_neg,max_le_iff] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨hl,hr'⟩ := abs_le.mp h₁
  obtain ⟨hl',hu'⟩ := abs_le.mp h₂
  simp only [error,Prod.norm_def,Real.norm_eq_abs]
  have h₄ : |a.1| ≤ ((B:ℝ)+1) * V * ‖a‖ := by
    simp only [Prod.norm_def,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hl,hu'],by linarith only [hr',hl']⟩
  have h₅ : |a.2.2-(v-u)| ≤ ((B:ℝ)+1) * V * ‖a‖ := by
    simp only [Prod.norm_def,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hr',hu'],by linarith only [hl,hl']⟩
  simp only [Prod.norm_def,Real.norm_eq_abs] at h₄ h₅
  linarith only [h₄,h₅,h₃]

def Solver (γ b L : ℝ) : Prop :=
  L*b ≤ 1/2 ∧ ∀ u ∈ Icc (0:ℝ) (2*b), ∀ v ∈ Icc (0:ℝ) (2*b),
    ∃ a, fanEnd γ (T γ u) a = T γ v ∧ error a (v-u) ≤ L*b*|v-u| ∧ cost a ≤ 2*|v-u|

theorem solver (hg : 1 < γ) :
    ∃ η L : ℝ, 0 < η ∧ 0 < L ∧ ∀ b ∈ Ioc (0:ℝ) η, Solver γ b L := by
  obtain ⟨A,hA,ht⟩ := lin hg
  let s := entropy γ (reference γ)
  obtain ⟨r,B,R,hr,hB,_,hf⟩ := riemann_strength hg 0 s
  let M := 4*B+2
  have hM : 0 < M := by unfold M; positivity
  let L := 3*A*M*(2*B)
  have hL : 0 < L := by unfold L; positivity
  let η := min (r/4) (min (1/M) (1/2/L))
  refine ⟨η,L,by unfold η; positivity,hL,?_⟩
  rintro b ⟨hb,hb'⟩
  obtain ⟨h₁,h₂,h₃⟩ := (and_congr Iff.rfl le_min_iff).mp (le_min_iff.mp hb')
  have hm : M*b ≤ 1 := (le_div_iff₀' hM).mp h₂
  have hl : L*b ≤ 1/2 := (le_div_iff₀' hL).mp h₃
  have h2 : 2*b ≤ M*b :=
    mul_le_mul_of_nonneg_right (by unfold M; linarith only [hB]) hb.le
  refine ⟨hl,?_⟩
  rintro u ⟨hu,hu'⟩ v ⟨hv,hv'⟩
  have huv : |u-v| ≤ 2*b := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨Q,hQ,_,_,_,hcost,_⟩ := hf u u s v v s
    (by rw [sub_zero,abs_of_nonneg hu]; exact hu'.trans (h2.trans hm))
    (by simp) (by rw [sub_zero,abs_of_nonneg hv]; exact hv'.trans (h2.trans hm))
    (by simp) (by linarith only [huv,h₁])
  let a : Point := (u-Q,starJump γ u s v s Q,v-Q)
  have he : fanEnd γ (T γ u) a = T γ v := fanEnd_star hg hQ
  have ha : ‖a‖ ≤ 2*B*|v-u| := by
    simp only [a,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_sub_comm u Q,abs_sub_comm v Q,
      abs_sub_comm v u]
    rw [sub_self,abs_zero,add_zero] at hcost
    constructor
    · linarith only [hcost,abs_nonneg (Q-v),abs_nonneg (starJump γ u s v s Q)]
    constructor <;> linarith only [hcost,abs_nonneg (Q-u),abs_nonneg (Q-v),
      abs_nonneg (starJump γ u s v s Q)]
  have ha' : ‖a‖ ≤ M*b := by
    rw [abs_sub_comm] at ha
    unfold M
    linarith only [ha,mul_le_mul_of_nonneg_left huv hB.le,hb]
  have herr : error a (v-u) ≤ L*b*|v-u| := by
    refine (ht (by rw [abs_of_nonneg hu]; exact hu'.trans h2) ha' hm he).trans ?_
    exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by unfold L; ring)
  refine ⟨a,he,herr,?_⟩
  have hh := herr.trans (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
  unfold error at hh
  unfold cost
  linarith only [hh,abs_nonneg (v-u),abs_sub_le a.2.2 (v-u) 0,
    show |a.2.2-0| = |a.2.2| by rw [sub_zero],show |v-u-0| = |v-u| by rw [sub_zero]]

variable {r q : Row} {p : Point} {i : Fin 3} {U : ℝ → Point} {I : Row → Prop}

variable {a : ℝ}
def price (i : Fin 3) : ℝ := if i = 2 then 0 else 1
def other (r : Row) := ∑ j ∈ Finset.range r.n, price (r.i j)*|r.d j|

theorem push_other (r : Row) (p : Point) (i : Fin 3) (x d s : ℝ) :
    other (r.push p i x d s) = other r + price i * |d| := by
  simp only [other,Row.push,Finset.sum_range_succ,lt_self_iff_false,ite_false]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by simp only [Finset.mem_range.mp hj,ite_true]

/-- A partial construction with an invariant on the already built physical row. -/
def Cast (I : Row → Prop) (γ δ D : ℝ) (K : Set Point) (x : ℝ) (U : ℝ → Point)
    (p : Point) (w a : ℝ) : Prop :=
  ∃ r : Row, Good γ δ D K r ∧ (∀ j < r.n, r.a j ≤ x) ∧
    r.read = U ∧ r.p r.n = p ∧ r.mass = w ∧ other r = a ∧ I r

def Stable (I : Row → Prop) (x : ℝ) (i : Fin 3) :=
  ∀ r, I r → ∀ p d s, I (r.push p i x d s)

theorem Cast.tail (h : Cast I γ δ D K x U p w a) : cut x p U = U := by
  obtain ⟨r,g,h,rfl,rfl,rfl,_⟩ := h
  exact Built.tail (a := r.acoustic) ⟨r,g,h,rfl,rfl,rfl,rfl⟩

theorem Cast.finish {J : Row → Prop} (h : Cast I γ δ D K x U p w a) (H : Box γ D ε K)
    (hδ : 0 < δ) (hx : x ∈ Icc (0:ℝ) 4)
    (keep : d ≠ 0 → ∀ r, I r → ∀ p s, J (r.push p i x d s)) (zero : d = 0 → ∀ r, I r → J r)
    (hb : w+|d| ≤ ε) (hi : 0 < d → i ≠ 1 → d ≤ δ) :
    let q := spaceWave γ i d p
    Cast J γ δ D K x (cut x q U) q (w+|d|) (a+price i*|d|) := by
  intro q
  by_cases hd : d = 0
  · have he : q = p := by simp [q,hd,spaceWave_zero H.gas]
    rw [he,h.tail]
    obtain ⟨r,hg,hp,rfl,rfl,rfl,rfl,hi'⟩ := h
    rw [hd,abs_zero,mul_zero,add_zero,add_zero]
    exact ⟨r,hg,hp,rfl,rfl,rfl,rfl,zero hd _ hi'⟩
  obtain ⟨r,hg,hp,rfl,rfl,rfl,rfl,hi'⟩ := h
  obtain ⟨s,hs,hm⟩ := H.single hδ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hg.stop hb hi
  let t := r.push q i x d s
  have ht (j : ℕ) (_ : j < t.n) : t.a j ≤ x := by
    simp only [t,Row.push]
    split
    · exact hp _ ‹_›
    exact le_rfl
  have he : t.p t.n = q := by simp [t,Row.push]
  refine ⟨t,hg.push H.lip hx hp hd hs hm,ht,?_,he,(r.cost_push _ _ _ _ _).1,push_other _ _ _ _ _ _,keep hd _ hi' _ _⟩
  funext y
  by_cases hy : x ≤ y
  · rw [cut,ite_eq_left hy,t.read_last (fun j hj => (ht j hj).trans hy),he]
  rw [cut,ite_eq_right hy]
  exact r.read_push y (lt_of_not_ge hy)

theorem Cast.single (h : Cast I γ δ D K x U p w a) (H : Box γ D ε K)
    (hδ : 0 < δ) (hx : x ∈ Icc (0:ℝ) 4)
    (keep : ∀ r, I r → ∀ p s, I (r.push p i x d s)) (hb : w+|d| ≤ ε) (hi : 0 < d → i ≠ 1 → d ≤ δ) :
    let q := spaceWave γ i d p
    Cast I γ δ D K x (cut x q U) q (w+|d|) (a+price i*|d|) :=
  h.finish H hδ hx (fun _ r hr p s => keep r hr p s) (fun _ _ hr => hr) hb hi

/-- Resolve one arbitrary wave into admissible fronts. There is no
uniformity condition on the number of positive steps. -/
theorem Cast.sign_wave (h : Cast I γ δ D K x U p w a) (H : Box γ D ε K)
    (hδ : 0 < δ) (hx : x ∈ Icc (0:ℝ) 4) (i : Fin 3) (keep : ∀ r, I r → ∀ p d' s, (0 ≤ d → 0 ≤ d') → I (r.push p i x d' s)) (hb : w+|d| ≤ ε) :
    let q := spaceWave γ i d p
    Cast I γ δ D K x (cut x q U) q (w+|d|) (a+price i*|d|) := by
  by_cases hn : d ≤ 0 ∨ i = 1
  · exact h.single H hδ hx (fun r h p s => keep r h p d s id) hb (fun h₁ h₂ => False.elim (h₂ (hn.resolve_left h₁.not_ge)))
  push Not at hn
  obtain ⟨n,hN,hd,h₀,h₁,he,_⟩ := fan_division H.gas i p hn.1.le hδ
  let z := d/(n:ℝ)
  let P (k : ℕ) := spaceWave γ i (k*z) p
  have hz : 0 ≤ z := hd.1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hN)
  have hzn : n*z = d := mul_div_cancel₀ d hn'.ne'
  have hstep (k : ℕ) (hk : k ≤ n) :
      Cast I γ δ D K x (cut x (P k) U) (P k) (w+k*z) (a+price i*(k*z)) := by
    induction k with
    | zero =>
      have hp : P 0 = p := h₀
      simpa [hp,h.tail] using h
    | succ k ih =>
      have hk' : (↑(k+1 : ℕ) : ℝ)*z ≤ d :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hz).trans_eq hzn
      rw [Nat.cast_succ,add_mul,one_mul] at hk'
      have hbd : w + k*z + |z| ≤ ε := by
        rw [abs_of_nonneg hz]
        rw [abs_of_pos hn.1] at hb
        linarith only [hk',hb]
      have ht := (ih (Nat.le_of_succ_le hk)).single (i := i) H hδ hx (fun r h p s => keep r h p z s (fun _ => hz)) hbd (fun _ _ => hd.2)
      have hP : P (k+1) = spaceWave γ i z (P k) := he k hk
      simpa only [hP,Nat.cast_succ,add_mul,one_mul,cut_cut,mul_add,
        abs_of_nonneg hz,add_assoc] using ht
  have hP : P n = spaceWave γ i d p := h₁
  simpa only [hP,hzn,abs_of_pos hn.1] using hstep n le_rfl


theorem Cast.wave (h : Cast I γ δ D K x U p w a) (H : Box γ D ε K)
    (hδ : 0 < δ) (hx : x ∈ Icc (0:ℝ) 4) (i : Fin 3) (keep : Stable I x i) (hb : w+|d| ≤ ε) :
    let q := spaceWave γ i d p
    Cast I γ δ D K x (cut x q U) q (w+|d|) (a+price i*|d|) :=
  h.sign_wave H hδ hx i (fun r hr p z s _ => keep r hr p z s) hb

def Early (r : Row) : Prop := ∀ i < r.n, r.a i ≤ 1 → r.i i = 2 → 0 ≤ r.d i

theorem Early.keep {r : Row} (h : Early r) (p s) (hd : i = 2 → 0 ≤ d) :
    Early (r.push p i x d s) := by
  intro j _ ha hi
  by_cases he : j < r.n
  · simp only [Row.push,ite_eq_left he] at ha hi ⊢
    exact h j he ha hi
  simp only [Row.push,ite_eq_right he] at hi ⊢
  exact hd hi

theorem Cast.fan (h : Cast I γ δ D K x U p w a) (H : Box γ D ε K)
    (hδ : 0 < δ) (hx : x ∈ Icc (0:ℝ) 4) (d : Point)
    (keep : ∀ i, Stable I x i)
    (hb : w + (|d.1| + |d.2.2| + |d.2.1|) ≤ ε) :
    let q := fanEnd γ p d
    Cast I γ δ D K x (cut x q U) q (w + (|d.1| + |d.2.2| + |d.2.1|)) (a+|d.1|+|d.2.1|) := by
  have h₁ := h.wave (d := d.1) H hδ hx 0 (keep _)
    (by linarith only [hb,abs_nonneg d.2.2,abs_nonneg d.2.1])
  have h₂ := h₁.wave (d := d.2.1) H hδ hx 1 (keep _)
    (by linarith only [hb,abs_nonneg d.2.2])
  have h₃ := h₂.wave (d := d.2.2) H hδ hx 2 (keep _) (by linarith only [hb])
  rw [show w + (|d.1| + |d.2.2| + |d.2.1|) = w + |d.1| + |d.2.1| + |d.2.2| by ring]
  simpa [fanEnd,cut_cut,add_assoc,price] using h₃


theorem Cast.early_fan (h : Cast Early γ δ D K x U p w a) (H : Box γ D ε K)
    (hδ : 0 < δ) (hx : x ∈ Icc (0:ℝ) 4) (d : Point)
    (hd : 0 ≤ d.2.2)
    (hb : w + (|d.1| + |d.2.2| + |d.2.1|) ≤ ε) :
    let q := fanEnd γ p d
    Cast Early γ δ D K x (cut x q U) q (w + (|d.1| + |d.2.2| + |d.2.1|)) (a+|d.1|+|d.2.1|) := by
  have h₁ := h.wave (d := d.1) H hδ hx 0 (fun _ h p _ s => h.keep p s (by simp))
    (by linarith only [hb,abs_nonneg d.2.2,abs_nonneg d.2.1])
  have h₂ := h₁.wave (d := d.2.1) H hδ hx 1 (fun _ h p _ s => h.keep p s (by simp))
    (by linarith only [hb,abs_nonneg d.2.2])
  have h₃ := h₂.sign_wave (d := d.2.2) H hδ hx 2 (fun _ h p _ s e => h.keep p s (fun _ => e hd)) (by linarith only [hb])
  rw [show w + (|d.1| + |d.2.2| + |d.2.1|) = w + |d.1| + |d.2.1| + |d.2.2| by ring]
  simpa [fanEnd,cut_cut,add_assoc,price] using h₃


/-- The first block of physical fronts is untouched by subsequent appends. -/
structure Pre (r q : Row) : Prop where
  len : r.n ≤ q.n
  pts : ∀ j < r.n, q.p j = r.p j
  keep : ∀ j < r.n, q.a j = r.a j ∧ q.i j = r.i j ∧ q.d j = r.d j

theorem Pre.refl (r) : Pre r r := ⟨le_rfl,fun _ _ => rfl,fun _ _ => ⟨rfl,rfl,rfl⟩⟩

theorem Pre.trans {s : Row} (h : Pre r q) (g : Pre q s) : Pre r s := by
  refine ⟨h.len.trans g.len,fun j hj => (g.pts _ (hj.trans_le h.len)).trans (h.pts _ hj),?_⟩
  intro j hj
  obtain ⟨a,i,d⟩ := g.keep _ (hj.trans_le h.len)
  rw [a,i,d]
  exact h.keep _ hj

theorem Pre.stable : Stable (Pre r) x i := by
  intro q h p d s
  exact h.trans ⟨Nat.le_succ _,fun j hj => by simp [Row.push,hj.le],fun j hj => by simp [Row.push,hj]⟩

def Held (r : Row) (x : ℝ) (q : Row) :=
  Pre r q ∧ ∀ j, r.n ≤ j → j < q.n → q.a j = x ∧ q.i j ≠ 2

theorem Held.stable (hi : i ≠ 2) : Stable (Held r x) x i := by
  intro q h p d s
  refine ⟨Pre.stable q h.1 p d s,?_⟩
  intro j hj hj'
  by_cases he : j < q.n
  · simpa only [Row.push,he,ite_true] using h.2 j hj he
  simp [Row.push,he,hi]

/-- At a downward train jump, the last front is the only right-going
front of the block. Its magnitude has a relative error bounded by L b. -/
structure Down (b L x w : ℝ) (r q : Row) : Prop where
  pre : Pre r q
  here : ∀ j, r.n ≤ j → j < q.n → q.a j = x ∧ (q.i j = 2 → q.d j < 0)
  only : ∀ i, r.n ≤ i → i < q.n → q.i i = 2 → ∀ j, r.n ≤ j → j < q.n → q.i j = 2 → i = j
  last : 0 < w → ∃ j, r.n ≤ j ∧ j < q.n ∧ q.i j = 2 ∧ j+1=q.n ∧ |q.d j+w| ≤ L*b*w

theorem Down.early (h : Down b L x w r q) (e : Early r) (hx : 1 < x) : Early q := by
  intro i hi ha hf
  by_cases he : i < r.n
  · obtain ⟨h₁,h₂,h₃⟩ := h.pre.keep i he
    rw [h₃]
    exact e i he (h₁.symm.trans_le ha) (h₂.symm.trans hf)
  exact False.elim (hx.not_ge ((h.here i (le_of_not_gt he) hi).1.symm.trans_le ha))

theorem down (H : Box γ D ε K) (hd : 0 < δ) (S : Solver γ b L)
    (hr : Good γ δ D K r) (hp : r.p r.n = T γ u) (hx : x ∈ Icc (0:ℝ) 4)
    (ho : ∀ j < r.n, r.a j ≤ x) (hu : u ∈ Icc (0:ℝ) (2*b))
    (hw : w ∈ Icc (0:ℝ) u) (hm : r.mass + 2*w ≤ ε) :
    ∃ q, Good γ δ D K q ∧ (∀ j < q.n, q.a j ≤ x) ∧ q.read = cut x (T γ (u-w)) r.read ∧
      q.p q.n = T γ (u-w) ∧ q.mass ≤ r.mass + 2*w ∧ q.mass ≤ r.mass + min 2 (1+L*b)*w ∧ other q ≤ other r + L*b*w ∧ Down b L x w r q := by
  obtain ⟨a,he,ha,hc⟩ := S.2 u hu (u-w) ⟨sub_nonneg.mpr hw.2,
    (sub_le_self _ hw.1).trans hu.2⟩
  have hw' := hw.1
  rw [show u-w-u = -w by ring,abs_neg,abs_of_nonneg hw'] at hc ha
  unfold cost at hc
  simp only [error,sub_neg_eq_add] at ha
  have h₀ : |a.2.2+w| ≤ L*b*w := by linarith only [ha,abs_nonneg a.1,abs_nonneg a.2.1]
  have h₁ := (abs_le.mp (h₀.trans (mul_le_mul_of_nonneg_right S.1 hw'))).2
  have h₂ : a.2.2 ≤ 0 := by linarith only [h₁,hw']
  have h : Cast (Held r x) γ δ D K x r.read (T γ u) r.mass (other r) :=
    ⟨r,hr,ho,rfl,hp,rfl,rfl,Pre.refl _,fun _ hj hj' => (hj.not_gt hj').elim⟩
  have g := h.wave (d := a.1) H hd hx 0 (Held.stable (by decide))
    (by linarith only [hm,hc,abs_nonneg a.2.1,abs_nonneg a.2.2])
  have f := g.wave (d := a.2.1) H hd hx 1 (Held.stable (by decide))
    (by linarith only [hm,hc,abs_nonneg a.2.2])
  have endstep : a.2.2 ≠ 0 → ∀ s, Held r x s → ∀ p t, Down b L x w r (s.push p 2 x a.2.2 t) := by
    intro hn s h p t
    refine ⟨Pre.stable s h.1 p _ t,?_,?_,?_⟩
    · intro j hj hj'
      by_cases he : j < s.n
      · simp [Row.push,he,(h.2 j hj he).1,(h.2 j hj he).2]
      -- This branch only occurs when the new wave is nonzero.
      simp [Row.push,he,lt_of_le_of_ne h₂ hn]
    · have aux (i) (hi : r.n ≤ i) (hi' : i < s.n+1) (he : (s.push p 2 x a.2.2 t).i i = 2) :
          i = s.n := by
        by_cases hi'' : i < s.n
        · exact ((h.2 i hi hi'').2 (by simpa [Row.push,hi''] using he)).elim
        omega
      intro i h₁ h₂ h₃ j h₄ h₅ h₆
      exact (aux i h₁ h₂ h₃).trans (aux j h₄ h₅ h₆).symm
    intro _
    exact ⟨s.n,h.1.len,Nat.lt_succ_self _,by simp [Row.push],rfl,by simpa [Row.push] using h₀⟩
  have zero : a.2.2 = 0 → ∀ s, Held r x s → Down b L x w r s := by
    intro hz s h
    exact ⟨h.1,fun j hj hj' => ⟨(h.2 j hj hj').1,fun hi =>
      ((h.2 j hj hj').2 hi).elim⟩,fun j hj hj' hi => ((h.2 j hj hj').2 hi).elim,fun hw => (by linarith only [h₁,hz,hw])⟩
  have end' := f.finish (d := a.2.2) (i := 2) H hd hx endstep zero
    (by linarith only [hm,hc]) (fun h => (h₂.not_gt h).elim)
  rw [fanEnd] at he
  dsimp only at end'
  rw [he,cut_cut,cut_cut] at end'
  obtain ⟨s,hg,ho',hr',hp',hm',hh,ht⟩ := end'
  simp [price] at hh
  refine ⟨s,hg,ho',hr',hp',by linarith only [hm',hc],?_,by linarith only [hh,ha,abs_nonneg (a.2.2+w)],ht⟩
  rw [min_eq_right (show 1+L*b ≤ 2 by linarith only [S.1])]
  rw [abs_of_nonpos h₂] at hm'
  linarith only [hm',ha,neg_le_abs (a.2.2+w)]

def Shot (b L x w : ℝ) (r : Row) (j : ℕ) :=
  j < r.n ∧ r.a j = x ∧ r.i j = 2 ∧ r.d j < 0 ∧ |r.d j+w| ≤ L*b*w

theorem Shot.keep {j} (a : Shot b L x w r j) (h : Pre r q) : Shot b L x w q j := by
  obtain ⟨ha,hi,hd⟩ := h.keep j a.1
  exact ⟨a.1.trans_le h.len,by rw [ha,hi,hd]; exact a.2⟩

theorem Down.shot (h : Down b L x w r q) (hw : 0 < w) :
    ∃ j, r.n ≤ j ∧ Shot b L x w q j := by
  obtain ⟨j,hj,hj',hi,_,hd⟩ := h.last hw
  exact ⟨j,hj,hj',(h.here _ hj hj').1,hi,(h.here _ hj hj').2 hi,hd⟩

/-- The return fan occupies exactly the prefix indexed below k.
Different nonzero trailers have different slots even when offsets tie. -/
structure Train (b L : ℝ) (W Z : Fin n → ℝ) (r : Row) (k : ℕ) (slot : Fin n → ℕ) : Prop where
  count : k ≤ r.n
  extra : r.mass ≤ (∑ j ∈ Finset.range k, |r.d j|) + min 2 (1+L*b)*∑ i,W i
  early : Early r
  ret : ∀ j < k, r.a j = 0
  sign : ∀ j, k ≤ j → j < r.n → r.i j = 2 → r.d j < 0
  shot : ∀ i, 0 < W i → k ≤ slot i ∧ Shot b L (3-Z i) (W i) r (slot i)
  order : ∀ i j, i < j → 0 < W i → 0 < W j → slot j < slot i

theorem make_train (H : Box γ D ε K) (hd : 0 < δ) (S : Solver γ b L)
    (hm : 8*b ≤ ε) (W Z : Fin n → ℝ) (u x : ℝ)
    (hw : ∀ i, 0 ≤ W i) (hz : Monotone Z) (hl : ∀ i, Z i ∈ Icc (0:ℝ) (1/2))
    (hu : 0 ≤ u) (hB : u + ∑ i, W i ≤ 2*b)
    (hx : x ∈ Icc (0:ℝ) 3) (hs : ∀ i, 3-Z i ≤ x) :
    ∃ r k slot, Good γ δ D K r ∧ (∀ j < r.n, r.a j ≤ x) ∧
      (∀ y ∈ Ioo (0:ℝ) 3, r.read y = T γ (trainQ u W Z (y-3))) ∧
      r.p r.n = T γ u ∧ r.mass ≤ 2*u + 4*∑ i, W i ∧
      other r ≤ L*b*(u+2*∑ i,W i) ∧ Train b L W Z r k slot := by
  induction n generalizing u x with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero,mul_zero] at hB ⊢
    obtain ⟨a,ha,ha',hc⟩ := S.2 0 ⟨le_rfl,hu.trans hB⟩ u ⟨hu,hB⟩
    rw [sub_zero,abs_of_nonneg hu] at hc
    let e : Row := ⟨0,fun _ => base γ,fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 0⟩
    have he : Good γ δ D K e := by constructor <;> simp [e,Row.mass]
    have he' : Cast Early γ δ D K 0 e.read (T γ 0) 0 0 :=
      ⟨e,he,by simp [e],rfl,rfl,by simp [Row.mass,e],by simp [other,e],by simp [Early,e]⟩
    rw [sub_zero,abs_of_nonneg hu] at ha'
    unfold error at ha'
    have hpos : 0 ≤ a.2.2 := by
      linarith only [ha',abs_nonneg a.1,abs_nonneg a.2.1,neg_le_abs (a.2.2-u),
        mul_le_mul_of_nonneg_right S.1 hu,hu]
    have hf := he'.early_fan H hd (by norm_num) a hpos
      (show 0 + cost a ≤ ε by linarith only [hc,hm,hB,hu])
    dsimp only at hf
    rw [ha,zero_add] at hf
    obtain ⟨r,hr,ho,hread,hp,hc',he'',hearly⟩ := hf
    refine ⟨r,r.n,Fin.elim0,hr,fun j hj => (ho _ hj).trans hx.1,?_,hp,hc'.trans_le hc,?_,
      le_rfl,by simp [Row.mass],hearly,fun j hj => le_antisymm (ho j hj) (hr.loc _ hj).1,
      fun _ h h' => (h.not_gt h').elim,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    · intro y hy
      simp [hread,cut,hy.1.le,trainQ]
    linarith only [ha',he'',abs_nonneg (a.2.2-u)]
  | succ n ih =>
    let W' := fun i : Fin n => W i.succ
    let Z' := fun i : Fin n => Z i.succ
    have hsum : ∑ i, W i = W 0 + ∑ i, W' i := Fin.sum_univ_succ W
    rw [hsum] at hB ⊢
    have hnn : 0 ≤ ∑ i, W' i := Finset.sum_nonneg (fun i _ => hw _)
    have hw₀ := hw 0
    have hx' : 3-Z 0 ∈ Icc (0:ℝ) 3 :=
      ⟨by linarith only [(hl 0).2],by linarith only [(hl 0).1]⟩
    obtain ⟨r,k,slot,hr,ho,hread,hp,hc,hother,ht⟩ :=
      ih W' Z' (u+W 0) (3-Z 0) (fun i => hw _)
        (fun i j h => hz (Fin.succ_le_succ_iff.mpr h)) (fun i => hl _) (add_nonneg hu hw₀)
        (by linarith only [hB]) hx' (fun i => sub_le_sub_left (hz (Fin.zero_le _)) _)
    obtain ⟨q,hq,ho',hread',hp',hc',htight,hother',hs'⟩ :=
      down H hd S hr hp ⟨hx'.1,hx'.2.trans (by norm_num)⟩ ho
        ⟨add_nonneg hu hw₀,by linarith only [hB,hnn]⟩
        (show W 0 ∈ Icc (0:ℝ) (u+W 0) from ⟨hw₀,by linarith only [hu]⟩)
        (by linarith only [hc,hB,hm,hu])
    rw [add_sub_cancel_right] at hread' hp'
    have hslot : ∃ j, 0 < W 0 → r.n ≤ j ∧ Shot b L (3-Z 0) (W 0) q j := by
      by_cases h : 0 < W 0
      · obtain ⟨j,hj⟩ := hs'.shot h
        exact ⟨j,fun _ => hj⟩
      exact ⟨0,fun a => (h a).elim⟩
    obtain ⟨j,hj⟩ := hslot
    refine ⟨q,k,Fin.cons j slot,hq,fun i hi => (ho' _ hi).trans (hs 0),?_,hp',
      by linarith only [hc,hc'],by linarith only [hother,hother'],
      ht.count.trans hs'.pre.len,?_,hs'.early ht.early (by linarith only [(hl 0).2]),?_,?_,?_,?_⟩
    · intro y hy
      rw [hread']
      unfold trainQ
      rw [Fin.sum_univ_succ]
      by_cases he : 3-Z 0 ≤ y
      · have hzero (i : Fin (n+1)) : ¬ y-3 < -Z i := by
          linarith only [he,hz (Fin.zero_le i)]
        have he' : (∑ i : Fin n, if y-3 < -Z i.succ then W i.succ else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => ite_eq_right (hzero _)
        simp only [cut,ite_eq_left he,ite_eq_right (hzero 0),he',add_zero]
      rw [cut,ite_eq_right he,hread y hy,ite_eq_left (show y-3 < -Z 0 by linarith only [he])]
      simp only [trainQ,W',Z',add_assoc]
    · have he : (∑ i ∈ Finset.range k, |q.d i|) = ∑ i ∈ Finset.range k, |r.d i| :=
        Finset.sum_congr rfl fun i hi => congrArg abs
          (hs'.pre.keep i ((Finset.mem_range.mp hi).trans_le ht.count)).2.2
      rw [he,hsum]
      linarith only [ht.extra,htight]
    · intro i hi
      exact (hs'.pre.keep i (hi.trans_le ht.count)).1.trans (ht.ret i hi)
    · intro i hi hi' hi₂
      by_cases h : i < r.n
      · obtain ⟨_,he,hf⟩ := hs'.pre.keep _ h
        rw [hf]
        exact ht.sign _ hi h (he.symm.trans hi₂)
      exact (hs'.here i (le_of_not_gt h) hi').2 hi₂
    · intro i
      refine Fin.cases ?_ (fun a => ?_) i
      · intro hw
        simpa only [Fin.cons_zero] using And.intro (ht.count.trans (hj hw).1) (hj hw).2
      intro hw
      obtain ⟨ha,hshot⟩ := ht.shot a hw
      simpa only [Fin.cons_succ,W',Z'] using And.intro ha (hshot.keep hs'.pre)
    intro i l
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases (fun hi => (lt_irrefl _ hi).elim) (fun z hi h0 hw => ?_) l
      simpa only [Fin.cons_zero,Fin.cons_succ] using
        ((ht.shot z hw).2.1.trans_le (hj h0).1)
    refine Fin.cases (fun hi => ((Fin.zero_le _).not_gt hi).elim)
      (fun z hi ha hz => ?_) l
    simpa only [Fin.cons_succ] using ht.order a z (Fin.succ_lt_succ_iff.mp hi) ha hz
theorem add_input (H : Box γ D ε K) (hδ : 0 < δ) {n : ℕ} (P F : ℕ → Point)
    (hq : Good γ δ D K q) (hl : ∀ j < q.n, q.a j ≤ 3)
    (h₀ : q.p q.n = P 0) (he : ∀ j < n+2, fanEnd γ (P j) (F j) = P (j+1))
    (hm : q.mass + (∑ j ∈ Finset.range (n+2), (|(F j).1| + |(F j).2.2| + |(F j).2.1|)) ≤ ε) :
    ∃ r : Row, Good γ δ D K r ∧ r.p r.n = P (n+2) ∧
      r.mass = q.mass + (∑ j ∈ Finset.range (n+2), (|(F j).1| + |(F j).2.2| + |(F j).2.1|)) ∧
      Pre q r ∧ (∀ y < 3, r.read y = q.read y) ∧
      ∀ y ∈ Ioo (0:ℝ) 1, r.read (3+y) = P (⌊y*((n:ℝ)+1)⌋₊+1) := by
  let m (k : ℕ) := ∑ j ∈ Finset.range k, (|(F j).1| + |(F j).2.2| + |(F j).2.1|)
  let pos (k : ℕ) := 3+(k:ℝ)/(n+1:ℝ)
  have start (k) : 3 ≤ pos k := le_add_of_nonneg_right (by positivity)
  let cell (y : ℝ) := ⌊y*((n:ℝ)+1)⌋₊+1
  have hnp : 0 < (n:ℝ)+1 := by positivity
  have aux (k : ℕ) (hk : k ≤ n+2) : ∃ U t, Cast (Pre q) γ δ D K (pos k) U (P k) (q.mass + m k) t ∧
      (∀ y < 3, U y = q.read y) ∧
      ∀ y ∈ Ioo (0:ℝ) 1, U (3+y) = P (min k (cell y)) := by
    induction k with
    | zero =>
      exact ⟨q.read,other q,⟨q,hq,fun j hj => (hl _ hj).trans (start 0),rfl,h₀,by simp [m],
        rfl,Pre.refl q⟩,fun _ _ => rfl,fun y hy => by simp [q.read_last (x := 3+y)
          (fun i hi => (hl i hi).trans (le_add_of_nonneg_right hy.1.le)),h₀]⟩
    | succ k ih =>
      obtain ⟨U,t,hB,hleft,hU⟩ := ih (Nat.le_of_succ_le hk)
      have hk' : k ≤ n+1 := Nat.le_of_succ_le_succ hk
      have hx : pos k ∈ Icc (0:ℝ) 4 := by
        have h1 : (k:ℝ)/(n+1:ℝ) ≤ 1 := (div_le_one hnp).mpr (by exact_mod_cast hk')
        exact ⟨le_trans (by norm_num) (start k),by unfold pos; linarith only [h1]⟩
      have hm' : q.mass + m (k+1) ≤ ε :=
        (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          (fun j _ _ => by positivity))).trans hm
      unfold m at hm'
      rw [Finset.sum_range_succ,← add_assoc] at hm'
      have h₁ := hB.fan H hδ hx (F k) (fun _ => Pre.stable) hm'
      dsimp only at h₁
      rw [he k hk] at h₁
      let W := cut (pos k) (P (k+1)) U
      refine ⟨W,t+|(F k).1|+|(F k).2.1|,?_,?_,?_⟩
      · obtain ⟨r,hr,hx,hU',hp,hm'',ho,ha⟩ := h₁
        have hle : pos k ≤ pos (k+1) := by
          unfold pos
          gcongr
          omega
        refine ⟨r,hr,fun j hj => (hx j hj).trans hle,hU',hp,?_,ho,ha⟩
        simpa only [m,Finset.sum_range_succ,add_assoc] using hm''
      · intro y hy
        rw [show W y = U y from ite_eq_right (not_le.mpr (hy.trans_le (start k))),hleft y hy]
      intro y hy
      have hle : pos k ≤ 3+y ↔ k < cell y := by
        unfold pos
        rw [add_le_add_iff_left,div_le_iff₀ hnp]
        unfold cell
        rw [Nat.lt_succ_iff,Nat.le_floor_iff (mul_pos hy.1 hnp).le]
      unfold W cut
      split
      · rename_i h
        rw [min_eq_left (hle.mp h)]
      rename_i h
      have h₃ : cell y ≤ k := le_of_not_gt (mt hle.mpr h)
      rw [hU y hy,min_eq_right h₃,min_eq_right (h₃.trans (Nat.le_succ k))]
  obtain ⟨U,_,⟨r,hr,_,hrU,hp,hM,_,ha⟩,hleft,hU⟩ := aux (n+2) le_rfl
  refine ⟨r,hr,hp,hM,ha,fun y hy => by rw [hrU,hleft y hy],?_⟩
  intro y hy
  have hlt : y*((n:ℝ)+1) < n+1 := by nlinarith only [hy.2,hnp]
  have hcell : cell y ≤ n+2 := by
    have hh : ⌊y*((n:ℝ)+1)⌋₊ < n+1 :=
      (Nat.floor_lt (mul_pos hy.1 hnp).le).mpr (by simpa using hlt)
    unfold cell
    omega
  rw [hrU,hU y hy,min_eq_right hcell]




/-- Only the incoming datum is sampled on a uniform grid. The row to
its left is preserved, including the main pulse exactly at the interface. -/
theorem input (H : Box γ D ε K) :
    ∃ η B : ℝ, 0 < η ∧ 0 < B ∧ ∀ g : Profile, Near 1 (reference γ) η g →
    let V := initialSize (reference γ) g
    ∃ f : Profile, Tendsto (fun m => l1 1 (stepTail f (reference γ) m) g) atTop (𝓝 0) ∧
      ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∀ a : Row, Good γ δ D K a →
      (∀ j < a.n, a.a j ≤ 3) → a.p a.n = base γ → a.mass + B*V ≤ ε →
      ∃ r, Good γ δ D K r ∧ r.p r.n = base γ ∧ r.mass ≤ a.mass + B*V ∧ Pre a r ∧
        (∀ y < 3, r.read y = a.read y) ∧
        ∀ y ∈ Ioo (0:ℝ) 1, slabProfile γ r.slab 0 (3+y) = stepTail f (reference γ) m y := by
  have hg := H.gas
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨η,B,_,_,hη,hB,_,_,hs⟩ := initial_solver hg hp
  refine ⟨η,B,hη,hB,?_⟩
  intro g hw V
  obtain ⟨_,_,f,_,ht,h⟩ := hs g hw
  refine ⟨f,ht,?_⟩
  intro n δ hd a ha hl ha' hm
  obtain ⟨_,_,hx,_,_,_,_,_,_,Q,hQ,_,hM⟩ := h n
  let q := sampleRow (fun x => log (pressure γ (f x))) (log (pressure γ (reference γ))) n
  let v := sampleRow (fun x => f x 1) (reference γ 1) n
  let s := sampleRow (fun x => entropy γ (f x)) (entropy γ (reference γ)) n
  let P (j : ℕ) : Point := (q j,v j,s j)
  let F (j : ℕ) : Point := (q j-Q j,starJump γ (q j) (s j) (q (j+1)) (s (j+1)) (Q j),
    q (j+1)-Q j)
  have he (j : ℕ) (hj : j < n+2) : fanEnd γ (P j) (F j) = P (j+1) :=
    (hQ j hj).2.1
  have href : pressure γ (reference γ) = 1 :=
    pressure_conserved hg (w := triple γ 0 1) (one_pos.trans hg)
  have hv : reference γ 1 = 0 := rfl
  have h₀ : P 0 = base γ := by simp [P,q,v,s,sampleRow,href,hv,base]
  have h₁ : P (n+2) = base γ := by simp [P,q,v,s,sampleRow,href,hv,base]
  have hmass : (∑ j ∈ Finset.range (n+2), (|(F j).1| + |(F j).2.2| + |(F j).2.1|)) ≤
      B*V := by
    simp only [F,show ∀ i j, |q i-Q j| = |Q j-q i| from fun _ _ => abs_sub_comm _ _]
    exact hM
  obtain ⟨r,hr,hr',he',hpre,hread,hf⟩ := add_input H hd P F ha hl (ha'.trans h₀.symm) he
    ((add_le_add le_rfl hmass).trans hm)
  refine ⟨r,hr,hr'.trans h₁,he'.trans_le (add_le_add le_rfl hmass),hpre,hread,?_⟩
  intro y hy
  rw [r.read_slab,hf y hy,hx y hy]
  rfl

theorem l1_split {f g h : Profile} (W Z : Fin n → ℝ)
    (hl : ∀ x ∈ Ioo (0:ℝ) 3, f x = trainState γ (trainQ b W Z (x-3)))
    (hr : ∀ y ∈ Ioo (0:ℝ) 1, f (3+y) = h y) :
    l1 4 f (fun x => New12.train γ b W Z g (x-3)) = l1 1 h g := by
  let Φ := (Ioo (0:ℝ) 1).indicator fun y => ‖h y - g y‖
  unfold l1 dx
  rw [← integral_indicator measurableSet_Ioo,← integral_indicator measurableSet_Ioo,
    ← integral_add_right_eq_self Φ (-3:ℝ)]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (3:ℝ)] with x hx
  rcases lt_or_gt_of_ne hx with h'|h'
  · have hy : x-3 ∉ Ioo (0:ℝ) 1 := fun hz => by linarith only [h',hz.1]
    by_cases h0 : 0 < x
    · have hm : x-3 ∈ Ioo (-3:ℝ) 0 := by constructor <;> linarith
      have hh : x ∈ Ioo (0:ℝ) 4 := ⟨h0,by linarith only [h']⟩
      simp only [Φ,Set.indicator_of_mem hh,hl x ⟨h0,h'⟩,New12.train,ite_eq_right hy,
        ite_eq_left hm,← sub_eq_add_neg,Set.indicator_of_notMem hy,sub_self,norm_zero]
    have hh : x ∉ Ioo (0:ℝ) 4 := fun h => h0 h.1
    simp [Φ,hh,hy,← sub_eq_add_neg]
  by_cases h4 : x < 4
  · have hy : x-3 ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith
    have hh : x ∈ Ioo (0:ℝ) 4 := ⟨by linarith only [h'],h4⟩
    have he := hr _ hy
    rw [show 3+(x-3) = x by ring] at he
    simp only [Φ,Set.indicator_of_mem hh,New12.train,ite_eq_left hy,he,← sub_eq_add_neg,
      Set.indicator_of_mem hy]
  have hy : x-3 ∉ Ioo (0:ℝ) 1 := fun h => h4 (by linarith only [h.2])
  have hh : x ∉ Ioo (0:ℝ) 4 := fun h => h4 h.2
  simp [Φ,hh,hy,← sub_eq_add_neg]


/-- Head row through the last right-going main front, before attaching
the independently sampled BV datum. -/
structure Head (h : TrainData n c b) (L : ℝ) (r : Row)
    (k j : ℕ) (slot : Fin n → ℕ) : Prop where
  main : Shot b L 3 b r j
  last : j+1 = r.n
  early : Early r
  ret : ∀ i < k, r.a i = 0
  sign : ∀ i, k ≤ i → i < r.n → r.i i = 2 → r.d i < 0
  shot : ∀ i, 0 < h.w i → slot i < j ∧ Shot b L (3-h.z i) (h.w i) r (slot i)
  order : ∀ i l, i < l → 0 < h.w i → 0 < h.w l → slot l < slot i
  small : other r ≤ 4*L*b^2
  left : k ≤ j
  extra : r.mass ≤ (∑ i ∈ Finset.range k, |r.d i|) + |r.d j| + (L*b^2+min 2 (1+L*b)*∑ i,h.w i)

theorem head (H : Box γ D ε K) (hd : 0 < δ) (S : Solver γ b L) (hL : 0 < L)
    (hm : 8*b ≤ ε) (h : TrainData n c b) (hb : 0 < b) (hc : c ≤ 1) :
    ∃ r k j slot, Good γ δ D K r ∧ (∀ i < r.n, r.a i ≤ 3) ∧
      (∀ y ∈ Ioo (0:ℝ) 3, r.read y = T γ (trainQ b h.w h.z (y-3))) ∧
      r.p r.n = base γ ∧ r.mass ≤ 8*b ∧ Head h L r k j slot := by
  have hw : ∑ i,h.w i ≤ b := h.total.trans
    (mul_le_of_le_one_left hb.le (Real.sqrt_le_one.mpr hc))
  obtain ⟨r,k,slot,hr,ho,hu,hp,hc',ht,hh⟩ := make_train H hd S hm h.w h.z b 3
    h.nonneg h.ordered h.positions hb.le (by linarith only [hw]) (by norm_num)
    (fun i => sub_le_self _ (h.positions i).1)
  obtain ⟨q,hq,hq',hread,hend,hcost,_,hother,hs⟩ := down H hd S hr hp (by norm_num) ho
    ⟨hb.le,by linarith only [hb]⟩ (show b ∈ Icc (0:ℝ) b from ⟨hb.le,le_rfl⟩)
    (by linarith only [hc',hw,hm])
  obtain ⟨j,hj,hj',hi,hlast,hd'⟩ := hs.last hb
  have hkj := hh.count.trans hj
  rw [sub_self] at hend
  refine ⟨q,k,j,slot,hq,hq',?_,hend,by linarith only [hcost,hc',hw],
    ⟨hj',(hs.here _ hj hj').1,hi,(hs.here _ hj hj').2 hi,hd'⟩,
    hlast,hs.early hh.early (by norm_num),?_,?_,?_,hh.order,?_,hkj,?_⟩
  · intro y hy
    rw [hread,cut,ite_eq_right (not_le.mpr hy.2),hu y hy]
  · intro i h
    exact (hs.pre.keep i (h.trans_le hh.count)).1.trans (hh.ret _ h)
  · intro i h₁ h₂ h₃
    by_cases h : i < r.n
    · obtain ⟨_,he,hf⟩ := hs.pre.keep _ h
      rw [hf]
      exact hh.sign _ h₁ h (he.symm.trans h₃)
    exact (hs.here _ (le_of_not_gt h) h₂).2 h₃
  · intro i hw
    exact ⟨(hh.shot i hw).2.1.trans_le hj,(hh.shot i hw).2.keep hs.pre⟩
  · linarith only [ht,hother,mul_le_mul_of_nonneg_left hw (mul_pos hL hb).le]
  have he : (∑ i ∈ Finset.range k, |q.d i|) = ∑ i ∈ Finset.range k, |r.d i| :=
    Finset.sum_congr rfl fun i hi => congrArg abs
      (hs.pre.keep i ((Finset.mem_range.mp hi).trans_le hh.count)).2.2
  rw [he]
  -- The excess mass in the main block consists entirely of non-right waves.
  have hh' : q.mass - other q ≤ r.mass - other r + |q.d j| := by
    unfold Row.mass other
    rw [← hlast,Finset.sum_range_succ,Finset.sum_range_succ,hi,
      show price 2 = 0 by simp [price],zero_mul,add_zero,add_sub_right_comm]
    apply add_le_add_left
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    rw [← Finset.sum_subset (Finset.range_mono hj) (f := fun i =>
        |q.d i| - price (q.i i)*|q.d i|) (by
          intro i hm₁ hi'
          have hn : q.i i ≠ 2 := by
            intro he'
            exact False.elim (by
              have hneq := hs.only i (le_of_not_gt (mt Finset.mem_range.mpr hi'))
                ((Finset.mem_range.mp hm₁).trans hj') he' j hj hj' hi
              exact (Finset.mem_range.mp hm₁).ne hneq)
          simp [price,hn])]
    apply le_of_eq
    exact Finset.sum_congr rfl fun i hi => by
      obtain ⟨_,ha,hb⟩ := hs.pre.keep _ (Finset.mem_range.mp hi)
      rw [ha,hb]
  linarith only [hh.extra,hh',hother]

variable {h : TrainData n c b} {k j : ℕ} {slot : Fin n → ℕ}
  {a : SlabData} {η V : ℝ}

/-- A positional perturbation and speed reset preserve all physical
front data needed for the bookkeeping estimates. -/
structure View (η : ℝ) (q : Row) (a : SlabData) : Prop where
  len : q.n ≤ a.m
  wave : ∀ i : Fin a.m, i.val < q.n → a.f i = q.front i.val
  near : ∀ i : Fin a.m, i.val < q.n → |slabPos a 0 i - q.a i.val| ≤ η

def Pulse (b L η x w : ℝ) (a : SlabData) (i : Fin a.m) :=
  family (a.f i) = 2 ∧ shock (a.f i) = some true ∧
    |size (a.f i)-w| ≤ L*b*w ∧ |slabPos a 0 i-x| ≤ η

def rightPlus (η : ℝ) (a : SlabData) :=
  ∑ i, if η < slabPos a 0 i ∧ family (a.f i) = 2 ∧ shock (a.f i) = none
    then size (a.f i) else 0
def noise (a : SlabData) (j : Fin a.m) :=
  ∑ i, if family (a.f i) ≠ 2 ∨ j < i then size (a.f i) else 0
def rest (a : SlabData) (j : Fin a.m) :=
  ∑ i, if 1/2 < slabPos a 0 i ∧ i ≠ j then size (a.f i) else 0

structure Layout (h : TrainData n c b) (L V η : ℝ) (a : SlabData) where
  main : Fin a.m
  trailer : ∀ i, 0 < h.w i → Fin a.m
  front : Pulse b L η 3 b a main
  behind : ∀ i hi, trailer i hi < main ∧ Pulse b L η (3-h.z i) (h.w i) a (trailer i hi)
  order : ∀ i l, i < l → ∀ hi hl, trailer l hl < trailer i hi
  plus : rightPlus η a ≤ V
  small : noise a main ≤ 4*L*b^2+V
  early : (∑ i : Fin a.m with slabPos a 0 i ≤ 1/2 ∧ family (a.f i) = 2 ∧
    shock (a.f i) = some true, size (a.f i)) ≤ V
  tight : rest a main ≤ L*b^2 + min 2 (1+L*b)*∑ i,h.w i + V

theorem Layout.extra (p : Layout h L V η a) :
    rest a p.main ≤ L*b^2 + 2*∑ i,h.w i + V :=
  p.tight.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun i _ => h.nonneg i)) _) _)

theorem Layout.sharp_extra (p : Layout h L V η a) :
    rest a p.main ≤ L*b^2 + (1+L*b)*∑ i,h.w i + V :=
  p.tight.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Finset.sum_nonneg fun i _ => h.nonneg i)) _) _)

def Layout.restartAt (p : Layout h L V η a) (s : Fin a.m → ℝ) :
    Layout h L V η (restart a 0 s) where
  main := p.main
  trailer := p.trailer
  front := by unfold Pulse; rw [restart_eq]; exact p.front
  behind i hi := by unfold Pulse; rw [restart_eq]; exact p.behind i hi
  order := p.order
  plus := by unfold rightPlus; rw [restart_eq]; exact p.plus
  small := p.small
  early := by rw [restart_eq]; exact p.early
  tight := by unfold rest; rw [restart_eq]; exact p.tight

theorem View.shot (g : View η q a) (u : Shot b L x w q j) :
    Pulse b L η x w a ⟨j,u.1.trans_le g.len⟩ := by
  let i : Fin a.m := ⟨j,u.1.trans_le g.len⟩
  have hv := g.wave i u.1
  have hh := g.near i u.1
  obtain ⟨_,hx,hi,hd,he⟩ := u
  change Pulse _ _ _ _ _ _ i
  unfold Pulse
  rw [hv]
  change |slabPos a 0 i - q.a j| ≤ η at hh
  rw [hx] at hh
  have hs : |-q.d j-w| = |q.d j+w| := by rw [← neg_add',abs_neg]
  simp only [Row.front,show i.val=j from rfl,hi,size,family,shock,
    SliceFront.physicalMass,SliceFront.extra,abs_of_neg hd,add_zero,
    not_le.mpr hd,hs]
  exact ⟨rfl,by decide,he,hh⟩

theorem View.sum (g : View η q a) (F : Fin a.m → ℝ)
    (hf : ∀ i, F i ≤ size (a.f i)) (Z : ℕ → ℝ)
    (hz : ∀ i : Fin a.m, i.val < q.n → F i ≤ Z i.val) :
    ∑ i, F i ≤ (∑ i ∈ Finset.range q.n, Z i) + (mass a-q.mass) := by
  let G (i : ℕ) := if h : i < a.m then size (a.f ⟨i,h⟩) - F ⟨i,h⟩ else 0
  have he : (∑ i ∈ Finset.range a.m, G i) = mass a - ∑ i,F i := by
    rw [← Fin.sum_univ_eq_sum_range, mass,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [G,i.isLt]
  have hh : q.mass - ∑ i ∈ Finset.range q.n, Z i ≤ mass a - ∑ i,F i := by
    rw [← he,Row.mass,← Finset.sum_sub_distrib]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono g.len)
      (f := G) ?_)
    · refine Finset.sum_le_sum fun i hi => ?_
      have h := Finset.mem_range.mp hi
      have h' := h.trans_le g.len
      have hv : size (a.f ⟨i,h'⟩) = |q.d i| := by
        rw [g.wave _ h]
        simp [Row.front,size,SliceFront.physicalMass,SliceFront.extra]
      unfold G
      rw [dite_eq_left h',hv]
      exact sub_le_sub_left (hz ⟨i,h'⟩ h) _
    intro i hi _
    unfold G
    rw [dite_eq_left (Finset.mem_range.mp hi)]
    exact sub_nonneg.mpr (hf _)
  linarith only [hh]

theorem Head.layout (p : Head h L q k j slot) (g : View η q a)
    (he : η ≤ 1/2) (ht : mass a ≤ q.mass + V) : Nonempty (Layout h L V η a) := by
  let m : Fin a.m := ⟨j,p.main.1.trans_le g.len⟩
  have hr : ∀ i : Fin a.m, i.val < q.n → family (a.f i) = 2 → q.i i.val = 2 := by
    intro i hi hf
    rw [g.wave i hi] at hf
    change (q.i i.val).castSucc = 2 at hf
    generalize q.i i.val = l at *
    fin_cases l <;> first | rfl | contradiction
  have hn : ∀ i : Fin a.m, i.val < k → slabPos a 0 i ≤ η := by
    intro i hi
    have hv := (abs_le.mp (g.near i (hi.trans_le (p.left.trans p.main.1.le)))).2
    rwa [p.ret _ hi,sub_zero] at hv
  have hsize (i : Fin a.m) := (sizes (a.f i)).1
  refine ⟨m,fun i hi => ⟨slot i,(p.shot i hi).2.1.trans_le g.len⟩,
    g.shot p.main,fun i hi => ⟨(p.shot i hi).1,g.shot (p.shot i hi).2⟩,
    fun i l hil hi hl => p.order i l hil hi hl,?_,?_,?_,?_⟩
  · unfold rightPlus
    refine (g.sum _ (fun i => by split; exact le_rfl; exact hsize i) (fun _ => 0) ?_).trans
      (by simp; linarith only [ht])
    intro i hi
    split
    · rename_i h
      have hk : k ≤ i.val := le_of_not_gt fun hh => h.1.not_ge (hn i hh)
      have h₂ := hr _ hi h.2.1
      have h₃ := p.sign _ hk hi h₂
      have h₄ := h.2.2
      simp [g.wave i hi,Row.front,shock,h₂,not_le.mpr h₃] at h₄
    exact le_rfl
  · unfold noise
    refine (g.sum _ (fun i => by split; exact le_rfl; exact hsize i)
      (fun i => price (q.i i)*|q.d i|) ?_).trans
      (add_le_add p.small (by linarith only [ht]))
    intro i hi
    split
    · rename_i h
      have hnot : q.i i.val ≠ 2 := by
        intro h₂
        rcases h with h|h
        · exact h (by rw [g.wave i hi]; simp [Row.front,family,h₂])
        change j < i.val at h
        have := p.last
        omega
      simp [g.wave i hi,Row.front,size,SliceFront.physicalMass,SliceFront.extra,price,hnot]
    unfold price
    split <;> simp
  · rw [Finset.sum_filter]
    refine (g.sum _ (fun i => by split; exact le_rfl; exact hsize i) (fun _ => 0) ?_).trans
      (by simp; linarith only [ht])
    intro i hi
    split
    · rename_i hh
      have hx : q.a i.val ≤ 1 := by linarith only [hh.1,(abs_le.mp (g.near i hi)).1,he]
      have hi₂ := hr i hi hh.2.1
      have hn := p.early _ hi hx hi₂
      have hs := hh.2.2
      simp [g.wave i hi,Row.front,shock,hi₂,hn] at hs
    exact le_rfl
  unfold rest
  let z (i : ℕ) := if i < k ∨ i = j then 0 else |q.d i|
  have hz : (∑ i ∈ Finset.range q.n, z i) ≤ L*b^2+min 2 (1+L*b)*∑ i,h.w i := by
    let A := insert j (Finset.range k)
    have hA : A ⊆ Finset.range q.n := Finset.insert_subset
      (Finset.mem_range.mpr p.main.1) (Finset.range_mono (p.left.trans p.main.1.le))
    have hh : |q.d j| + (∑ i ∈ Finset.range k, |q.d i|) ≤
        q.mass - ∑ i ∈ Finset.range q.n, z i := by
      rw [Row.mass,← Finset.sum_sub_distrib]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hA
        (f := fun i => |q.d i|-z i) (fun i _ _ => by unfold z; split <;> simp))
      rw [show A = insert j (Finset.range k) from rfl,Finset.sum_insert
        (by simpa using p.left : j ∉ Finset.range k)]
      simp only [z,or_true,ite_true,sub_zero]
      exact add_le_add le_rfl (Finset.sum_le_sum fun i hi =>
        by simp [Finset.mem_range.mp hi])
    linarith only [hh,p.extra]
  refine (g.sum _ (fun i => by split; exact le_rfl; exact hsize i) z ?_).trans
    (add_le_add hz (by linarith only [ht]))
  intro i hi
  split
  · rename_i h
    have he' : ¬ i.val < k := fun h' => h.1.not_ge ((hn _ h').trans he)
    have hj' : i.val ≠ j := fun h' => h.2 (Fin.ext h')
    simp [g.wave i hi,Row.front,size,SliceFront.physicalMass,SliceFront.extra,z,he',hj']
  unfold z
  split <;> simp


theorem slab_mass (r : Row) : mass r.slab = r.mass := by
  simp only [mass,Row.slab,Row.front,size,SliceFront.physicalMass,SliceFront.extra,
    add_zero,Row.mass]
  exact Fin.sum_univ_eq_sum_range (fun j => |r.d j|) _

private theorem launch {b : SlabData} {X : ℝ} (p : Layout h L V η b) (H : Box γ D ε K) (hd : 0 < δ)
    (ht : b.p 0 = base γ ∧ b.p b.m = b.p 0) (hm : (D+1)*mass b ≤ D*ε)
    (hf : ∀ j, family (b.f j) ≠ 3) (hs : ∀ j, 0 < size (b.f j))
    (ha : ∀ j, (b.f j).OnRow γ (δ/4) 2 K (b.p j.val) (b.p (j.val+1)) (b.s j))
    (ho : StrictMono (slabPos b 0)) (hw : ∀ j, slabPos b 0 j ∈ Icc 0 X) :
    ∃ c v, Start γ δ X K c v ∧ mass c = mass b ∧ Nonempty (Layout h L V η c) ∧
      slabProfile γ c 0 = slabProfile γ b 0 := by
  have hn : 0 ≤ mass b := Finset.sum_nonneg fun i _ => (sizes _).1
  have hd' : 0 < δ/4 := by positivity
  obtain ⟨u,hk⟩ := reset H hd' ht.1 (le_of_mul_le_mul_left (by linarith only [hm,hn]) H.lip.1)
    hf hs ha
  have h₁ : StrictMono (slabPos (restart b 0 u) 0) := by rwa [restart_eq]
  obtain ⟨w,r,hr⟩ := fly H hd' hd hk ht.1 hm (by norm_num : (0:ℝ) < 8+1) h₁.monotone
    (fun _ _ hij he => ((h₁ hij).ne he).elim)
  obtain ⟨v,hv,hv',hend,hbin,hmeet,hclear⟩ := NextRow12.truncate (by norm_num : (0:ℝ) < 8) hr
  refine ⟨restart (restart b 0 u) 0 w,v,⟨hv,hv',fun j => relax (hr.legal j) (by linarith),
    ht,⟨hr.start,hend⟩,hbin,hmeet,?_,quarter hr.legal,hf,?_⟩,rfl,⟨(p.restartAt u).restartAt w⟩,?_⟩
  · rwa [restart_eq,restart_eq]
  · rintro t ⟨ht',ht''⟩
    rcases ht'.eq_or_lt with h|h
    · rw [← h,restart_eq]
      exact h₁
    exact hclear t ⟨h,ht''⟩
  rw [restart_profile,restart_profile]

theorem of_good (p : Layout h L V η q.slab) (H : Box γ D ε K) (hd : 0 < δ)
    (hq : Good γ (δ/4) D K q) (he : q.p q.n = base γ)
    (hm : (D+1)*q.mass ≤ D*ε) (ho : StrictMono (slabPos q.slab 0)) :
    ∃ b v, Start γ δ 4 K b v ∧ mass b = q.mass ∧ Nonempty (Layout h L V η b) ∧
      slabProfile γ b 0 = slabProfile γ q.slab 0 := by
  have hmass := slab_mass q
  rw [← hmass]
  refine launch p H hd ⟨hq.start,he.trans hq.start.symm⟩ (by rwa [hmass]) ?_ ?_
    (fun j => hq.row _ j.isLt) ho ?_
  · intro j
    change (q.i j.val).castSucc ≠ 3
    generalize q.i j.val = i
    fin_cases i <;> decide
  · intro j
    change 0 < |q.d j.val| + 0
    simpa using abs_pos.mpr (hq.real _ j.isLt)
  intro j
  simpa [slabPos,Row.slab] using hq.loc _ j.isLt


theorem begin_row {g : Profile} {e : ℝ} (H : Box γ D ε K) (hd : 0 < δ)
    (p : Head h L q k j slot) (hp : Pre q r) (hr : Good γ (δ/4) D K r)
    (ht : r.mass ≤ q.mass + V) (he : r.p r.n = base γ) (hm : (D+1)*r.mass ≤ D*ε)
    (hi : Integrable g (dx 4)) (herr : l1 4 (slabProfile γ r.slab 0) g ≤ e)
    (hη : η ∈ Ioc (0:ℝ) (1/2)) :
    ∃ a v, Start γ δ 4 K a v ∧ mass a = r.mass ∧ Nonempty (Layout h L V η a) ∧
      l1 4 (slabProfile γ a 0) g ≤ e+η := by
  have hnear : ∀ᶠ k in atTop, ∀ i : Fin r.n, |(r.spread k).a i.val-r.a i.val| ≤ η := by
    refine eventually_all.mpr fun i => ?_
    have hm : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hx : Tendsto (fun k => (r.spread k).a i.val) atTop (𝓝 (r.a i.val)) := by
      simpa [Row.spread] using (((tendsto_const_nhds (x := (1:ℝ))).sub hm).mul_const
        (r.a i.val)).add (hm.mul_const (grid r.n i.val))
    exact (hx.eventually (closedBall_mem_nhds _ hη.1)).mono fun _ hh => by
      simpa only [mem_closedBall,Real.dist_eq] using hh
  obtain ⟨l,hl,hclose⟩ := (hnear.and ((Row.close hr).eventually (gt_mem_nhds hη.1))).exists
  have hg : View η q (r.spread l).slab := by
    refine ⟨hp.len,?_,?_⟩
    · intro i hi
      obtain ⟨_,h₁,h₂⟩ := hp.keep _ hi
      change SliceFront.wave (r.p i.val) (r.i i.val) (r.d i.val) = _
      rw [h₁,h₂,hp.pts _ hi]
      rfl
    intro i hi
    have he' := hl i
    simp only [slabPos,Row.slab,mul_zero,add_zero]
    rw [← (hp.keep i.val hi).1]
    exact he'
  obtain ⟨p'⟩ := p.layout hg hη.2 (by rw [slab_mass]; exact ht)
  obtain ⟨a,v,ha,ha',hu,hprof⟩ := of_good p' H hd (Row.valid hr l) he hm (Row.strict hr l)
  refine ⟨a,v,ha,ha',hu,?_⟩
  rw [hprof]
  have h₁ := (slab_near (γ := γ) (L := 4) (Row.strict hr l).monotone).1
  have h₂ := (slab_near (γ := γ) (L := 4) (r.mono_zero hr)).1
  exact (l1_tri h₁ h₂ hi).trans ((add_le_add hclose.le herr).trans_eq (add_comm _ _))

/-- Exact Riemann resolution of (5.2) at 0, 3-z_i and 3 in translated
coordinates. Splitting the interface via the reference state leaves the
input charge independent of the train. The approximation error is chosen
before the front mesh, the positional tolerance may be arbitrarily small. -/
theorem train_mesh (H : Box γ D ε K) {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) :
    ∃ α L B : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < L ∧ 0 < B ∧
    ∀ {n : ℕ} {c b : ℝ} {f : Profile} (h : TrainData n c b),
    0 < b → b ≤ α → c ≤ 1 → Near 1 (reference γ) b f →
    let g := fun x => New12.train γ b h.w h.z f (x-3)
    let V := B*initialSize (reference γ) f
    L*b ≤ 1/2 ∧ V ≤ B*b ∧
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ (m : ℕ) (δ η : ℝ), 0 < δ →
      η ∈ Ioc (0:ℝ) (1/2) → ∃ a v, Start γ δ 4 K a v ∧
      mass a ≤ 8*b + V ∧ 8*C*mass a ≤ 1 ∧ 2*mass a ≤ ρ ∧
      Nonempty (Layout h L V η a) ∧ l1 4 (slabProfile γ a 0) g ≤ e m + η := by
  obtain ⟨α,L,hα,hL,hsol⟩ := solver H.gas
  obtain ⟨β,B,hβ,hB,hinput⟩ := input H
  obtain ⟨_,_,hne⟩ := New12.train_near H.gas
  have hD := H.lip.1
  have hε := H.small
  let A := 8+B
  have hA : 0 < A := by unfold A; positivity
  let z := min 1 (min α (min β (min ((D*ε)/((D+1)*A))
    (min (1/(8*(C+1)*A)) (ρ/(2*A))))))
  refine ⟨z,L,B,by unfold z; positivity,min_le_left _ _,hL,hB,?_⟩
  intro n c b f h hb hb' hc hf g V
  simp only [z,le_min_iff] at hb'
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hb'
  have hs := hsol b ⟨hb,h2⟩
  have hh := (le_div_iff₀' (by positivity : 0 < (D+1)*A)).mp h4
  have hj := (le_div_iff₀' (by positivity : 0 < 8*(C+1)*A)).mp h5
  have hk := (le_div_iff₀' (by positivity : 0 < 2*A)).mp h6
  have hw : V ≤ B*b := mul_le_mul_of_nonneg_left (exact_initial_size hb.le hf).2.1 hB.le
  have hv : 0 ≤ V := mul_nonneg hB.le ENNReal.toReal_nonneg
  have htot : 8*b + V ≤ A*b := by unfold A; linarith only [hw]
  have hcap : A*b ≤ ε := le_of_mul_le_mul_left
    (by linarith only [hh,mul_pos hA hb]) hD
  obtain ⟨u,ht,hin⟩ := hinput f ⟨hf.1,hf.2.trans (ENNReal.ofReal_le_ofReal h3)⟩
  refine ⟨hs.1,hw,_,ht,?_⟩
  intro m δ η hd hη
  have hd' : 0 < δ/4 := by positivity
  obtain ⟨q,k,j,slot,hq,hl,hread,he,hm,p⟩ :=
    head H hd' hs hL (by linarith only [hcap,htot,hv]) h hb hc
  obtain ⟨r,hr,he',hm',hp,hleft,hright⟩ :=
    hin m (δ/4) hd' q hq hl he ((add_le_add hm le_rfl).trans (htot.trans hcap))
  have hrm : r.mass ≤ 8*b+V := hm'.trans (add_le_add hm le_rfl)
  have hrm' := hrm.trans htot
  have herr : l1 4 (slabProfile γ r.slab 0) g = l1 1 (stepTail u (reference γ) m) f := by
    refine l1_split h.w h.z ?_ hright
    intro y hy
    rw [r.read_slab,hleft y hy.2,hread y hy]
    rfl
  have hsmall : (D+1)*r.mass ≤ D*ε := by
    linarith only [hh,mul_le_mul_of_nonneg_left hrm' (by positivity : 0 ≤ D+1)]
  obtain ⟨a,t,ha,hmass,hplan,herr'⟩ := begin_row H hd p hp hr hm' he' hsmall
    (hne h hb.le h1 hc hf).1 herr.le hη
  refine ⟨a,t,ha,hmass.trans_le hrm,?_,?_,hplan,herr'⟩
  · rw [hmass]
    linarith only [hj,mul_le_mul_of_nonneg_left hrm' hC,mul_pos hA hb]
  rw [hmass]
  linarith only [hk,hrm']

end Glass.TrainMesh12



