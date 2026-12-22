import WholeLimit12

/-! The local Cauchy semigroup on the closure of finite runs.
The domain at duration r is closed in L¹. The law applies whenever
the original duration s+t is available, including at both endpoints. -/
noncomputable section
open Set Real MeasureTheory Filter Metric
open scoped Topology
namespace Glass.Cauchy12
open New12 Initial12 Evolution12 MixedGrid12
variable {γ X H T r s t : ℝ} {K : Set Point} {f g : Data}

def Domain (γ X H : ℝ) (K : Set Point) (r : ℝ) (f : Data) :=
  0 ≤ r ∧ Nonempty (Fragment γ X H K r f)

def Endpoint (γ X H : ℝ) (K : Set Point) (t : ℝ) (f g : Data) :=
  ∃ a : Fragment γ X H K t f, Tendsto (a.atTime t) atTop (𝓝 g)

def op (γ X H : ℝ) (K : Set Point) (t : ℝ) (f : Data) : Data := by
  classical
  exact if h : ∃ g, Endpoint γ X H K t f g then Classical.choose h else f

def Fragment.cut (a : Fragment γ X H K r f) (hs : s ≤ r) : Fragment γ X H K s f :=
  {a with right := fun n => (add_le_add_right hs _).trans (a.right n)}

def Fragment.later (a : Fragment γ X H K r f) (hs : 0 ≤ s) (ht : s+t ≤ r)
    (hl : Tendsto (a.atTime s) atTop (𝓝 g)) : Fragment γ X H K t g :=
  {a with u := fun n => a.u n+s
          left := fun n => add_nonneg (a.left n) hs
          right := fun n => by rw [add_assoc]; exact (add_le_add_right ht _).trans (a.right n)
          initial := hl}

theorem Domain.cut (hf : Domain γ X H K r f) (ht : t ∈ Icc 0 r) : Domain γ X H K t f :=
  ⟨ht.1,hf.2.map (fun a => a.cut ht.2)⟩

variable (hT : 0 < T) (h : Later γ H K T)
include hT h

theorem Domain.limit (hf : Domain γ X H K t f) :
    Endpoint γ X H K t f (op γ X H K t f) := by
  obtain ⟨a⟩ := hf.2
  obtain ⟨y,hy⟩ := a.limit hT h (right_mem_Icc.mpr hf.1)
  have he : ∃ g, Endpoint γ X H K t f g := ⟨y,a,hy⟩
  rw [op,dite_eq_left he]
  exact Classical.choose_spec he

theorem Fragment.tendsto (a : Fragment γ X H K r f) (ht : t ∈ Icc 0 r) :
    Tendsto (a.atTime t) atTop (𝓝 (op γ X H K t f)) := by
  have hf : Domain γ X H K t f := ⟨ht.1,⟨a.cut ht.2⟩⟩
  obtain ⟨b,hb⟩ := hf.limit hT h
  obtain ⟨y,hy⟩ := a.limit hT h ht
  have he := a.stable b h ht (right_mem_Icc.mpr ht.1) hy hb
  rw [dist_self,mul_zero] at he
  exact (dist_eq_zero.mp (le_antisymm he dist_nonneg)) ▸ hy

theorem op_zero (hf : Domain γ X H K r f) : op γ X H K 0 f = f := by
  obtain ⟨a⟩ := hf.2
  exact tendsto_nhds_unique (a.tendsto hT h (left_mem_Icc.mpr hf.1)) a.at_zero

theorem op_lipschitz (hf : Domain γ X H K t f) (hg : Domain γ X H K t g) :
    dist (op γ X H K t f) (op γ X H K t g) ≤ T*dist f g := by
  obtain ⟨a,ha⟩ := hf.limit hT h
  obtain ⟨b,hb⟩ := hg.limit hT h
  exact a.stable b h (right_mem_Icc.mpr hf.1) (right_mem_Icc.mpr hg.1) ha hb

theorem op_add (hs : 0 ≤ s) (ht : 0 ≤ t) (hf : Domain γ X H K (s+t) f) :
    Domain γ X H K t (op γ X H K s f) ∧
    op γ X H K (s+t) f = op γ X H K t (op γ X H K s f) := by
  obtain ⟨a⟩ := hf.2
  let b := a.later hs (le_refl (s+t)) (a.tendsto hT h ⟨hs,le_add_of_nonneg_right ht⟩)
  refine ⟨⟨ht,⟨b⟩⟩,?_⟩
  have he : a.atTime (s+t) = b.atTime t := by
    funext i
    simp only [Fragment.atTime,b,Fragment.later,add_assoc]
  have h₁ := a.tendsto hT h (right_mem_Icc.mpr hf.1)
  rw [he] at h₁
  exact tendsto_nhds_unique h₁ (b.tendsto hT h (right_mem_Icc.mpr ht))

theorem Fragment.error (a : Fragment γ X H K r f) (ht : t ∈ Icc 0 r) (n : ℕ) :
    dist (a.atTime t n) (op γ X H K t f) ≤ T*(dist (a.atTime 0 n) f + (a.δ n+a.B n)) := by
  have ht₁ := (tendsto_const_nhds (x := a.atTime t n)).dist (a.tendsto hT h ht)
  have ht₂ := ((((tendsto_const_nhds (x := a.atTime 0 n)).dist a.at_zero).add_const
    (a.δ n+a.B n)).add a.err).const_mul T
  simp only [add_zero] at ht₂
  exact le_of_tendsto_of_tendsto' ht₁ ht₂ (fun j => a.compare a h ht ht n j)

theorem Fragment.uniform (a : Fragment γ X H K r f) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 r, dist (a.atTime t n) (op γ X H K t f) < ε := by
  have hl : Tendsto (fun n => T*(dist (a.atTime 0 n) f + (a.δ n+a.B n))) atTop (𝓝 0) := by
    simpa using ((a.at_zero.dist (tendsto_const_nhds (x := f))).add a.err).const_mul T
  filter_upwards [hl.eventually (gt_mem_nhds he)] with n hn
  exact fun _ ht => (a.error hT h ht n).trans_lt hn

end Glass.Cauchy12
