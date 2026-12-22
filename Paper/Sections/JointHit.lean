import Paper.Sections.CompUpdate
import Paper.Sections.HitMap

/-! §8.5, (8.8). Positions are updated for all a labels, and masses only
for the designated compensators in J. -/
noncomputable section
open Set
namespace Glass
variable {ι κ ν : Type} [Fintype κ] [Fintype ν] {H h B V M₀ : ℝ}

def jointHit (a : TrialBand ι .a H) (P : ℝ → ℝ → CrossingBook ι κ ν)
    (J : Finset ι) (τ y : ι → ℝ) : (ι → ℝ) × (↥J → ℝ) :=
  (fun l => hitUpdate (a.X l) (τ l) (y l),fun j => compUpdate P H j)

def jointHitDomain (J : Finset ι) (H M₀ : ℝ) : Set ((ι → ℝ) × (↥J → ℝ)) :=
  Icc (fun _ => -2*H) (fun _ => 2*H) ×ˢ
    {m : ↥J → ℝ | (∀ j, 0 ≤ m j) ∧ (∑ j, m j) ≤ M₀}

variable {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν} {J : Finset ι} {τ y : ι → ℝ}

theorem jointHit_fixed :
    jointHit a P J τ y = ((fun l => a.X l 0),fun j : J => a.m j 0) ↔
    (∀ l, a.X l (τ l) = y l) ∧ (∀ l ∈ J, a.m l 0 = compUpdate P H l) := by
  constructor
  · intro he
    exact ⟨fun l => hitUpdate_fixed.mp (congrFun (congrArg Prod.fst he) l),
      fun l hl => (congrFun (congrArg Prod.snd he) ⟨l,hl⟩).symm⟩
  · rintro ⟨ht,hm⟩
    exact Prod.ext (funext fun l => hitUpdate_fixed.mpr (ht l))
      (funext fun j : J => (hm j j.property).symm)

theorem jointHit_range (a : TrialBand ι .a H) (P : ℝ → ℝ → CrossingBook ι κ ν)
    (J : Finset ι) (hH : 2 ≤ H) (hv : ∀ l, AcousticBand H (-1) (a.X l))
    (ht : ∀ l, τ l ∈ Icc 0 H) (hy : ∀ l, y l ∈ Icc (-1:ℝ) 2)
    (hm : (∑ l ∈ J, compUpdate P H l) ≤ M₀) :
    jointHit a P J τ y ∈ jointHitDomain J H M₀ := by
  have h (l : ι) := hitUpdate_range (a.lip l) (hv l) hH (ht l) (hy l)
  refine ⟨⟨fun l => (h l).1, fun l => (h l).2⟩,fun j => compUpdate_nonneg P H j,?_⟩
  change (∑ j : J, compUpdate P H j) ≤ M₀
  exact (Finset.sum_subtype J (fun _ => Iff.rfl) (compUpdate P H)).symm.trans_le hm

variable [Fintype ι]

theorem BookTrial.jointHit_balance (ht : BookTrial a d k P h B)
    (hs : TrialBand.BandBounds a d k V) (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B)
    (hf : jointHit a P J τ y = ((fun l => a.X l 0),fun j : J => a.m j 0)) :
    (∀ l, a.X l (τ l) = y l) ∧ ∀ l ∈ J, a.signedMass (spaceRate P ∘ la) l H = 0 ∧
      ∀ s ∈ Icc 0 H, a.m l s = a.signedMass (spaceRate P ∘ la) l s ∧
        a.m l s ∈ Icc 0 (runningDebit P H l H - runningDebit P H l s) := by
  obtain ⟨hx,hm⟩ := jointHit_fixed.mp hf
  exact ⟨hx,fun l hl => ht.fixed hs hH hh hB l (hm l hl)⟩

theorem jointHit_continuousOn {X : Type*} [TopologicalSpace X] {S : Set X}
    {A : X → TrialBand ι .a H} {D : X → TrialBand κ .d H} {K : X → TrialBand ν .k H}
    {Q : X → ℝ → ℝ → CrossingBook ι κ ν} {T Y : X → ι → ℝ}
    (J : Finset ι) (hH : 0 ≤ H) (hb : ∀ x ∈ S, BookTrial (A x) (D x) (K x) (Q x) h B)
    (hx : ∀ l, ContinuousOn (fun z : X × ℝ => (A z.1).X l z.2) (S ×ˢ Icc 0 H))
    (ht : ∀ l, ContinuousOn (fun x => T x l) S)
    (hy : ∀ l, ContinuousOn (fun x => Y x l) S)
    (hm : ∀ l, MapsTo (fun x => T x l) S (Icc 0 H))
    (hi : ∀ l ∈ J, ContinuousOn (fun x => (A x).m l 0) S)
    (hf : ∀ l ∈ J, ContinuousOn (fun x => (A x).signedMass (spaceRate (Q x) ∘ la) l H) S) :
    ContinuousOn (fun x => jointHit (A x) (Q x) J (T x) (Y x)) S := by
  have hp : ContinuousOn (fun x l => hitUpdate ((A x).X l) (T x l) (Y x l)) S :=
    continuousOn_pi.mpr fun l => hitUpdate_continuousOn (X := fun x => (A x).X l)
      hH (hx l) (ht l) (hy l) (hm l)
  have hc : ContinuousOn (fun x (j : J) => compUpdate (Q x) H j) S :=
    continuousOn_pi.mpr fun j => compUpdate_continuousOn hH hb j
      (hi j j.property) (hf j j.property)
  exact hp.prodMk hc

omit [Fintype ι] in
theorem jointHitDomain_compact (J : Finset ι) (H M₀ : ℝ) :
    IsCompact (jointHitDomain J H M₀) := by
  refine isCompact_Icc.prod ?_
  have hc : Continuous (fun m : ↥J → ℝ => ∑ j, m j) :=
    continuous_finsetSum _ (fun j _ => continuous_apply j)
  have hclosed : IsClosed (Ici (0 : ↥J → ℝ) ∩ {m : ↥J → ℝ | (∑ j, m j) ≤ M₀}) :=
    isClosed_Ici.inter (isClosed_le hc continuous_const)
  refine (isCompact_Icc (a := (0 : ↥J → ℝ)) (b := fun _ => M₀)).of_isClosed_subset
    hclosed ?_
  intro m hm
  exact ⟨hm.1,fun j => (Finset.single_le_sum (f := m) (fun i _ => hm.1 i)
    (Finset.mem_univ j)).trans hm.2⟩

omit [Fintype ι] in
theorem jointHitDomain_convex (J : Finset ι) (H M₀ : ℝ) :
    Convex ℝ (jointHitDomain J H M₀) := by
  refine (convex_Icc _ _).prod ?_
  intro x hx y hy a b ha hb hab
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
    (mul_le_mul_of_nonneg_left hy.2 hb)).trans_eq (by rw [← add_mul,hab,one_mul])

omit [Fintype ι] in
theorem jointHitDomain_nonempty (J : Finset ι) (hH : 0 ≤ H) (hm : 0 ≤ M₀) :
    (jointHitDomain J H M₀).Nonempty := by
  refine ⟨(fun _ => 0,fun _ => 0),⟨fun _ => ?_,fun _ => ?_⟩,
    fun _ => le_rfl,by simpa using hm⟩ <;> dsimp <;> linarith

end Glass
