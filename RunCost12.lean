import UnitStable12
import FiniteCost12

/-! A single finite comparison statement for the input and restart
problems. X bounds the initial support and L is the observation length. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace Glass.Evolution12
open New12 Initial12 Interaction12 Green12.Controlled TrainMesh12
variable {γ X L C H T δ B b c ε R : ℝ} {K : Set Point} {n m k : ℕ} {U : Path}

def Actual (γ X H δ B : ℝ) (K : Set Point) (U : Path) :=
  ∃ (G : FrontHistory) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (C M : ℝ) (m : ℕ) (r : Run G ι γ X δ C 2 K m),
    r.total ≤ M ∧ M ≤ H ∧ G.Evolves γ δ M B 2 K (reference γ) U

def Comparison (γ X L H : ℝ) (K : Set Point) (T : ℝ) :=
  ∀ {δ B δ' B' : ℝ} {U V : Path}, Actual γ X H δ B K U → Actual γ X H δ' B' K V →
    ∀ t ∈ Icc (0:ℝ) 8, l1 L (U t) (V t) ≤ T*(l1 L (U 0) (V 0) + (δ+B) + (δ'+B'))

theorem unit_actual (h : UnitRun γ b 2 H δ B K k U) : Actual γ 1 H δ B K U := by
  obtain ⟨_,_,M,hB,hM,_,G,ι,fi,de,C,m,r,ht,_,he⟩ := h
  exact ⟨G,ι,fi,de,C,M,m,r,ht,(le_add_of_nonneg_right hB).trans hM,he⟩

theorem Comparison.unit (h : Comparison γ 1 1 H K T) :
    UnitEstimate γ b 2 H K k T :=
  fun hu hv => h (unit_actual hu) (unit_actual hv)

theorem train_actual (h : FinitePath γ ε C B L R c b K n m U) :
    let A := 2*(8+B)*b
    Actual γ 4 A ((R*√c*b)*mesh m) ((1/2:ℝ)^(m+1)*A) K U := by
  intro A
  obtain ⟨d,V,Y,hV,⟨a⟩⟩ := h
  have htotal : a.p.run.total = 2*mass a.a :=
    (congrArg (fun x : ℝ => 2*x) (a.p.walk.book.track a.p.walk.routing).cohort.stock).trans
      (congrArg (fun x : ℝ => 2*x) a.p.stock)
  have hm : a.p.run.total ≤ A := by rw [htotal]; unfold A; linarith only [a.mass_le,hV]
  exact ⟨a.x.G,_,inferInstance,inferInstance,C,A,m,a.p.run,hm,le_rfl,a.uniform_tracking hV⟩

theorem Comparison.train (h : Comparison γ 4 6 (2*(8+B)*b) K T) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ FiniteEstimate γ ε C B L R c b K n T e := by
  let A := 2*(8+B)*b
  let err (i : ℕ) := (R*√c*b)*mesh i + (1/2:ℝ)^(i+1)*A
  have hd : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  have he : Tendsto err atTop (𝓝 0) := by
    simpa [err,pow_succ] using (hd.const_mul (R*√c*b)).add ((hp.mul_const (1/2:ℝ)).mul_const A)
  refine ⟨fun i => T*err i,by simpa using he.const_mul T,?_⟩
  intro m m' F G hF hG t ht
  exact (h (train_actual hF) (train_actual hG) t ht).trans_eq (by unfold err A; ring)

/-- Small-mass finite histories only. The comparison factor can depend
on the fixed mass cap and the box, but not the mesh or cutoff order. -/
def SmallComparison (γ : ℝ) : Prop :=
  ∀ K : Set Point, IsCompact K → ∃ ρ : ℝ, 0 < ρ ∧ ∀ H : ℝ, 0 < H → H ≤ ρ →
    (∃ T : ℝ, 0 < T ∧ Comparison γ 1 1 H K T) ∧
    (∃ T : ℝ, 0 < T ∧ Comparison γ 4 6 H K T)

end Glass.Evolution12
