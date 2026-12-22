import Actual12
import MainPath12
import TrainWide12
import Floor12
import Rear12

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Glass.TrainMesh12
open New12 Initial12 Interaction12 Evolution12 StartRow12 Walk12 Walk12.Chain

structure Passage {n : ℕ} {c b : ℝ} (d : TrainData n c b) (K : Set Point)
    (γ δ ε C L V η r : ℝ) (m : ℕ) (F : Path) (Y : ℝ → ℝ) where
  a : SlabData
  x : Chain
  J : ℕ
  p : x.Complete γ δ ε C 4 K J m a
  q : Layout d L V η (x.b 0)
  motion : p.MainPath q.main b r Y
  mass_le : mass a ≤ 8*b+V
  evolves : ∃ M B, x.G.Evolves γ δ M B 2 K (reference γ) F

def normal (D C B : ℝ) := 1 + 4*(8+B) + (D+1+C)*(2*(8+B))
variable {γ δ ε D C B L V η r c b : ℝ} {K : Set Point} {n m : ℕ}

theorem pack (H : Box γ D ε K) (hc : 0 < C) (hb : 0 < b) (hB : 0 < B)
    (hv : V ≤ B*b) {d : TrainData n c b} {a : SlabData} {x : Chain} {j : ℕ}
    (p : x.Complete γ δ ε C 4 K j m a) (q : Layout d L V η (x.b 0))
    {Y : ℝ → ℝ} (hy : p.MainPath q.main b r Y) (hm : mass a ≤ 8*b+V)
    {A Z : ℝ} (ha : b ≤ A) (hz : b ≤ Z) :
    let M := 2*(8+B)*b
    let J := normal D C B
    ∃ F, F 0 = slabProfile γ (x.b 0) 0 ∧
      Nonempty (Passage d K γ δ ε C L V η r m F Y) ∧
      New12.FiniteTracking γ 4 δ M ((1/2:ℝ)^(m+1)*M) 2 (J*A) (J*Z) K (reference γ) F := by
  intro M J
  have hD := H.lip.1
  have he : 2*mass a ≤ M := by unfold M; linarith only [hm,hv]
  have hJ : 0 ≤ J := by unfold J normal; positivity
  have hA : 4*acoustic a ≤ J*A := by
    have hw : acoustic a ≤ mass a := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (sizes _).1
      exact le_rfl
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha hJ)
    unfold J normal
    linarith only [hm,hw,hv,hb,show 0 ≤ (D+1+C)*(2*(8+B))*b by positivity]
  have hV : (D+1+C)*(2*mass a) ≤ J*Z := by
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ D+1+C)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left hz hJ))
    unfold J normal M
    linarith only [hb,show 0 ≤ 4*(8+B)*b by positivity]
  obtain ⟨F,hF,hG,hL⟩ := p.tracked H.gas H.lip he hA hV
  exact ⟨F,hF.trans p.profile.symm,⟨⟨a,x,j,p,q,hy,hm,_,_,hG⟩⟩,
    x.G,_,inferInstance,inferInstance,_,_,_,_,_,hG,hL⟩

theorem joint (H : Box γ D ε K) (hk : IsCompact K) :
    ∃ α C B L R Z : ℝ, 0 < α ∧ 0 < C ∧ 0 < B ∧ 0 < L ∧ 0 < R ∧ 0 < Z ∧ R = scale C D L B ∧
    ∀ {n : ℕ} {c b : ℝ} {f : Profile} (d : TrainData n c b),
    0 < b → b ≤ α → b ≤ c → c ≤ 1 → R*√c ≤ 1/256 →
    Near 1 (reference γ) (c*b) f →
    let g := fun x => New12.train γ b d.w d.z f (x-3)
    let V := B*initialSize (reference γ) f
    let r := R*√c*b
    ∃ (U W : Path) (Y : ℝ → ℝ) (F : ℕ → Path) (X : ℕ → ℝ → ℝ) (k : ℕ → ℕ),
      Admissible γ 4 8 U ∧ TimeLip 4 8 U ∧ SliceEq 4 (U 0) g ∧ New12.TrialBounds γ b Z f U ∧
      Admissible γ 6 8 W ∧ (∃ β, Budget 6 8 (reference γ) β W) ∧ (∀ t ∈ Icc 0 8, SliceEq 4 (U t) (W t)) ∧
      Y 0 = 0 ∧ MainMotion γ b r Y ∧ StrictMono k ∧
      (∀ m, Nonempty (Passage d K γ (r*mesh m) ε C L V (mesh m/2) r m (F m) (X m))) ∧
      TendstoUniformlyOn (fun n t => X (k n) t-3) Y atTop (Icc (0:ℝ) 2) ∧
      ∀ ζ : ℝ, 0 < ζ → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 8, l1 6 (F (k n) t) (W t) < ζ := by
  obtain ⟨α,C,B,L,R,hα,hC,hB,hL,hR,hscale,go⟩ := actual H hk
  have hD := H.lip.1
  have hJ : 1 ≤ normal D C B := by
    unfold normal
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 4*(8+B))).trans (le_add_of_nonneg_right (by positivity))
  have hZ : 0 < 4*(8+B) := by positivity
  obtain ⟨a,Z,ha,_,hz,limit⟩ := train_wide H.gas hk hJ hZ
  obtain ⟨s,hs,floor⟩ := train_floor H.gas
  refine ⟨min α (min a s),C,B,L,R,Z,by positivity,hC,hB,hL,hR,hz,hscale,?_⟩
  intro n c b f d hb hb' hbc hc hr hf g V r
  obtain ⟨hba,hbs⟩ := le_min_iff.mp hb'
  have hc' := hb.trans_le hbc
  have hr' : 0 < r := by unfold r; positivity
  have hf' : Near 1 (reference γ) b f :=
    ⟨hf.1,hf.2.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hb.le hc))⟩
  have hv : V ≤ B*b := mul_le_mul_of_nonneg_left (exact_initial_size hb.le hf').2.1 hB.le
  obtain ⟨h₁,h₂⟩ := floor d hb (le_min_iff.mp hbs).2 hc hf'
  obtain ⟨e,he,hs'⟩ := go d hb hba hbc hc hr hf
  let M := 2*(8+B)*b
  let J := normal D C B
  let aux (m : ℕ) := (1/2:ℝ)^(m+1)*M
  have step (m : ℕ) :
      ∃ F Y, Nonempty (Passage d K γ (r*mesh m) ε C L V (mesh m/2) r m F Y) ∧
        MainMotion γ b r Y ∧ |Y 0-3| ≤ mesh m/2 ∧ l1 4 (F 0) g ≤ e m + mesh m/2 ∧
        New12.FiniteTracking γ 4 (r*mesh m) M (aux m) 2
          (J*initialSize (soundPair γ (reference γ)) (fun y => soundPair γ (g (4*y))))
          (J*initialSize (reference γ) (fun y => g (4*y))) K (reference γ) F := by
    obtain ⟨hmp,hmu⟩ := Row.portion m
    obtain ⟨a,x,j,p,q,hm,hi,hrows⟩ := hs' m (r*mesh m) (mesh m/2) (by positivity)
      (mul_le_of_le_one_right hr'.le hmu) ⟨by positivity,by linarith⟩
    obtain ⟨Y,hy⟩ := p.from_rows q.main hrows
    obtain ⟨F,hF,hp,ht⟩ := pack H hC hb hB hv p q hy hm h₂ h₁
    exact ⟨F,Y,hp,hy.motion,by rw [hy.start]; exact q.front.2.2.2,by rw [hF]; exact hi,ht⟩
  choose F X hpass hmotion hstart herr htrack using step
  have hd : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd' : Tendsto (fun m => r*mesh m) atTop (𝓝 0) := by simpa using hd.const_mul r
  have hp : Tendsto (fun m => mesh m/2) atTop (𝓝 0) := by simpa using hd.div_const 2
  have hp' : Tendsto (fun m => e m + mesh m/2) atTop (𝓝 0) := by simpa using he.add hp
  have haux : Tendsto aux atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
    simpa only [aux,pow_succ,zero_mul] using (hpow.mul_const (1/2:ℝ)).mul_const M
  have hM : 0 < M := by unfold M; positivity
  have hbound (m) : M+aux m ≤ 4*(8+B)*b := by
    have hw : aux m ≤ M := mul_le_of_le_one_left hM.le
      (pow_le_one₀ (by norm_num) (by norm_num))
    exact (add_le_add le_rfl hw).trans_eq (by unfold M; ring)
  obtain ⟨U,hu,hlip,hf₀,htb,W,k,hw,hbw,heq,hk',hlim⟩ :=
    limit (δ := fun m => r*mesh m) (M := M) d hb (le_min_iff.mp hbs).1 hc hf'
      (by norm_num : (0:ℝ) ≤ 2) hd' haux (fun m => by unfold aux; positivity)
      hbound htrack (squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) herr hp')
  obtain ⟨σ,Y,hσ,_,_,hy,hy',hyu⟩ :=
    MainMotion.normalized (F := X ∘ k) (fun n => hmotion (k n)) (hp.comp hk'.tendsto_atTop)
      (fun n => by exact div_le_div_of_nonneg_right (Row.portion (k n)).2 (by norm_num))
      (fun n => hstart (k n))
  exact ⟨U,W,fun t => Y t - 3,F,X,k ∘ σ,hu,hlip,hf₀,htb,hw,hbw,heq,by simp [hy],
    hy',hk'.comp hσ,hpass,hyu,fun ζ hζ => hσ.tendsto_atTop.eventually (hlim ζ hζ)⟩
end Glass.TrainMesh12



