import NextRow12

/-! Zero-event launch. A front carrying several labels is charged only
once. The speeds of the separated row can be chosen afresh, preserving the
entire initial profile, to exclude triple meetings also at the deadline. -/

noncomputable section
open Set Filter
open scoped Topology

namespace Glass.StartRow12
open New12 Initial12 Evolution12 Interaction12 Refine12 Thin12 Respeed12

variable {γ δ D ε X C A V M e : ℝ} {K : Set Point} {b : SlabData} {g : Profile}
  {m : ℕ} {G : FrontHistory} {ι : Type} [Fintype ι] [DecidableEq ι]

def acoustic (b : SlabData) : ℝ :=
  ∑ j, if family (b.f j) = 1 then 0 else size (b.f j)

structure Start (γ δ X : ℝ) (K : Set Point) (b : SlabData) (v : ℝ) : Prop where
  time : 0 < v
  stop : v ≤ 8
  legal : RowOK γ δ K b
  tails : b.p 0 = base γ ∧ b.p b.m = b.p 0
  faces : Monotone (slabPos b 0) ∧ Monotone (slabPos b v)
  binary : Binary b v
  meet : v < 8 → ∃ i j, Incident b v i j
  window : ∀ j, slabPos b 0 j ∈ Icc 0 X
  fine : Quarter δ b
  physical : ∀ j, family (b.f j) ≠ 3
  clear : ∀ t ∈ Ico (0:ℝ) v, StrictMono (slabPos b t)

theorem Start.greatest {v : ℝ} (h : Start γ δ X K b v) :
    IsGreatest {t ∈ Icc (0:ℝ) 8 | Monotone (slabPos b t)} v := by
  refine ⟨⟨⟨h.time.le,h.stop⟩,h.faces.2⟩,?_⟩
  rintro t ⟨ht,hs⟩
  by_contra! hlt
  obtain ⟨i,j,hij,he,hv⟩ := h.meet (hlt.trans_le ht.2)
  have hu := hs (show i ≤ j by omega)
  unfold slabPos at he hu
  linarith only [he,hu,mul_pos (sub_pos.mpr hv) (sub_pos.mpr hlt)]

section
variable (r : Run G ι γ X δ C 2 K m)

include r in
/-- A positive initial front has a generation-zero witness. -/
theorem origin (j : Fin (G.b 0).m) (hp : 0 < size ((G.b 0).f j)) :
    family ((G.b 0).f j) ≠ 3 ∧ slabPos (G.b 0) 0 j ∈ Icc 0 X := by
  rw [r.exactSize 0 (Nat.zero_le _) j] at hp
  obtain ⟨i,hi⟩ := Finset.nonempty_of_sum_ne_zero hp.ne'
  obtain ⟨hb,hd,he⟩ := r.mem_occ.mp hi
  have hz := Nat.eq_zero_of_le_zero hb
  constructor
  · intro hf
    have hx := r.cutoff i ((r.aligned 0 (Nat.zero_le _) j i hb hd he).1.trans hf)
    rw [r.zero i hz] at hx
    omega
  have hs : r.tr.start i = j.val := he
  have ht := r.window i hz hd
  simpa [r.start,hs,FrontHistory.position,j.isLt] using ht

theorem budget :
    mass (G.b 0) ≤ r.tr.order.stock r.w 0 ∧
    acoustic (G.b 0) ≤ r.tr.order.moving r.w 0 := by
  constructor
  · unfold mass MeetingOrder.stock
    refine le_trans ?_ (r.tr.order.location_mass r.w r.nonneg 0 (G.b 0).m _)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [r.exactSize 0 (Nat.zero_le _) j]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => r.nonneg i)
    intro i hi
    obtain ⟨hb,_,he⟩ := r.mem_occ.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,he⟩
  unfold acoustic MeetingOrder.moving
  refine le_trans ?_ (r.tr.order.location_mass r.w r.nonneg 0 (G.b 0).m _)
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · exact Finset.sum_nonneg fun i _ => r.nonneg i
  rename_i h
  rw [r.exactSize 0 (Nat.zero_le _) j]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => r.nonneg i)
  intro i hi
  obtain ⟨hb,hd,he⟩ := r.mem_occ.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,
    fun hf => h ((r.aligned 0 (Nat.zero_le _) j i hb hd he).1.symm.trans hf)⟩,he⟩
end

/-- Accuracy alone need not place the old shock velocity in the band.
Re-assign legal speeds one front at a time using the mass already spent. -/
theorem reset (H : Box γ D ε K) (hd : 0 < δ)
    (h₀ : b.p 0 = base γ) (hm : mass b ≤ ε)
    (hf : ∀ j, family (b.f j) ≠ 3) (hs : ∀ j, 0 < size (b.f j))
    (ha : ∀ j, (b.f j).OnRow γ δ 2 K (b.p j.val) (b.p (j.val+1)) (b.s j)) :
    ∃ v, RowOK γ δ K (restart b 0 v) := by
  let w (k : ℕ) := ∑ j ∈ Finset.range k, atSite b j
  have hstep (j : Fin b.m) : w (j.val+1) = w j.val + size (b.f j) := by
    simp [w,Finset.sum_range_succ,atSite,j.isLt]
  have hw (k : ℕ) : 0 ≤ w k := by
    refine Finset.sum_nonneg fun j _ => ?_
    unfold atSite
    split
    · exact (sizes _).1
    exact le_rfl
  have cap (k : ℕ) (hk : k ≤ b.m) : w k ≤ ε := by
    rw [mass_range] at hm
    refine le_trans ?_ hm
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) ?_
    intro j hj _
    rw [atSite,dite_eq_left (Finset.mem_range.mp hj)]
    exact (sizes _).1
  have step (j : Fin b.m) (hp : ‖b.p j.val-base γ‖ ≤ D*w j.val) :
      ‖b.p (j.val+1)-base γ‖ ≤ D*w (j.val+1) ∧
      ∃ s, Legal γ δ K (b.f j) (b.p j.val) (b.p (j.val+1)) s := by
    have hh := ha j
    have hn := hf j
    have hz := hs j
    have hu := cap (j.val+1) j.isLt
    rw [hstep] at hu ⊢
    cases eq : b.f j with
    | auxiliary _ => exact (hn (by rw [eq]; rfl)).elim
    | wave a i d =>
      rw [eq] at hu hz hh
      simp only [size,SliceFront.physicalMass,SliceFront.extra,add_zero] at hu hz ⊢
      obtain ⟨he,hq,_,_,_,hacc⟩ := hh
      have small : 0 < d → i ≠ 1 → d ≤ δ := by
        intro hd' hi
        rw [ite_eq_right (not_or.mpr ⟨hd'.not_ge,hi⟩)] at hacc
        exact hacc.1
      obtain ⟨s,hlegal,_⟩ := make_step H hd (hw _) hp hu (abs_pos.mp hz) small
      rw [he,hq]
      exact ⟨step_bound H (hw _) hp hu i,s,hlegal⟩
  have bound (k : ℕ) (hk : k ≤ b.m) : ‖b.p k-base γ‖ ≤ D*w k := by
    induction k with
    | zero => simp [h₀,w]
    | succ k ih => exact (step ⟨k,hk⟩ (ih (Nat.le_of_succ_le hk))).1
  choose v hv using fun j : Fin b.m => (step j (bound _ j.isLt.le)).2
  exact ⟨v,hv⟩

/-- The launch only changes velocities. Strict order at time zero even
allows us to discard all the old velocity comparisons. -/
theorem launch (H : Box γ D ε K) (hd : 0 < δ)
    (ht : b.p 0 = base γ ∧ b.p b.m = b.p 0) (hm : (D+1)*mass b ≤ D*ε)
    (hf : ∀ j, family (b.f j) ≠ 3) (hs : ∀ j, 0 < size (b.f j))
    (ha : ∀ j, (b.f j).OnRow γ (δ/4) 2 K (b.p j.val) (b.p (j.val+1)) (b.s j))
    (ho : StrictMono (slabPos b 0)) (hw : ∀ j, slabPos b 0 j ∈ Icc 0 X) :
    ∃ c v, Start γ δ X K c v ∧ mass c = mass b ∧ acoustic c = acoustic b ∧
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
    ht,⟨hr.start,hend⟩,hbin,hmeet,?_,quarter hr.legal,hf,?_⟩,rfl,rfl,?_⟩
  · rwa [restart_eq,restart_eq]
  · rintro t ⟨ht',ht''⟩
    rcases ht'.eq_or_lt with h|h
    · rw [← h,restart_eq]
      exact h₁
    exact hclear t ⟨h,ht''⟩
  rw [restart_profile,restart_profile]

theorem of_good {q : Row} (H : Box γ D ε K) (hd : 0 < δ)
    (hq : Good γ (δ/4) D K q) (he : q.p q.n = base γ)
    (hm : (D+1)*q.mass ≤ D*ε) (ho : StrictMono (slabPos q.slab 0)) :
    ∃ b v, Start γ δ 4 K b v ∧ mass b = q.mass ∧ acoustic b = q.acoustic ∧
      slabProfile γ b 0 = slabProfile γ q.slab 0 := by
  have hmass : mass q.slab = q.mass := by
    simp only [mass,Row.slab,Row.front,size,SliceFront.physicalMass,SliceFront.extra,
      add_zero,Row.mass]
    exact Fin.sum_univ_eq_sum_range (fun j => |q.d j|) _
  have hac : acoustic q.slab = q.acoustic := by
    rw [acoustic,Row.acoustic,← Fin.sum_univ_eq_sum_range (fun j => fee (q.i j) (q.d j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Row.slab,Row.front,size,SliceFront.physicalMass,SliceFront.extra,add_zero,
      family,fee]
    generalize q.i j.val = i
    fin_cases i <;> simp
  rw [← hmass,← hac]
  refine launch H hd ⟨hq.start,he.trans hq.start.symm⟩ (by rwa [hmass]) ?_ ?_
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

attribute [local instance] Trial.fi Trial.de

/-- No access to the implementation of the original sampling algorithm
is required. Even a different realization of its first trial will do. -/
theorem of_first (H : Box γ D ε K) (hd : 0 < δ)
    {u : Trial γ 4 (δ/4) M 2 A V D K m g e} (hu : First u)
    (hm : (D+1)*M ≤ 2*D*ε) :
    ∃ b v, Start γ δ 4 K b v ∧ 8*u.C*mass b ≤ 1 ∧ 2*mass b ≤ M ∧
      4*acoustic b ≤ A ∧ (D+1+u.C)*(2*mass b) ≤ V ∧ l1 4 (slabProfile γ b 0) g ≤ e := by
  obtain ⟨h₁,h₂⟩ := budget u.r
  obtain ⟨hM,hA,hV⟩ := u.init
  have hD := H.lip.1
  have hC := u.r.coeff
  have h₃ : 2*mass (u.G.b 0) ≤ u.r.total := mul_le_mul_of_nonneg_left h₁ zero_le_two
  have h₄ := h₃.trans hM
  have hcap : (D+1)*mass (u.G.b 0) ≤ D*ε := by
    linarith only [hm,mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ D+1)]
  have hpos := hu.2.2.2.2
  have hloc := fun j => origin u.r j (hpos j)
  obtain ⟨b,v,hb,heq,heq',hp⟩ := launch H hd (u.r.tails 0 (Nat.zero_le _)) hcap
    (fun j => (hloc j).1) hpos (u.r.accuracy 0 (Nat.zero_le _)) hu.2.2.2.1
    (fun j => (hloc j).2)
  refine ⟨b,v,hb,?_⟩
  rw [heq,heq',hp]
  exact ⟨(mul_le_mul_of_nonneg_left h₁ (by positivity)).trans u.r.small,h₄,
    (mul_le_mul_of_nonneg_left h₂ (by norm_num)).trans hA,
    (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans hV,u.approx⟩

/-- The smallness radius can be fixed in advance by the interaction solver.
The sampling errors are chosen before the mesh, uniformly for all δ > 0. -/
theorem prepare (H : Box γ D ε K) (hC : 0 ≤ C) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η B J : ℝ, 0 < η ∧ 0 < B ∧ 1 ≤ J ∧
    ∀ g : Profile, Near 4 (reference γ) η g →
    2*B*full γ g ≤ ρ ∧
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ m : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ b v, Start γ δ 4 K b v ∧ 8*C*mass b ≤ 1 ∧ 2*mass b ≤ 2*B*full γ g ∧
        4*acoustic b ≤ J*moving γ g ∧ (D+1+C)*(2*mass b) ≤ J*full γ g ∧
        l1 4 (slabProfile γ b 0) g ≤ e m := by
  obtain ⟨a,B,J,ha,hB,hJ,hp⟩ := Initial12.prepare H hC
  have hD := H.lip.1
  have hε := H.small
  let η := min a (min (ρ/(2*B)) ((2*D*ε)/((D+1)*(2*B))))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,B,J,hη,hB,hJ,?_⟩
  intro g hg
  have hw : Near 1 (reference γ) η (unit g) :=
    window_near (U := fun _ => g) (by norm_num : (0:ℝ) < 4) hg
  have hV : full γ g ≤ η := (exact_initial_size hη.le hw).2.1
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (le_min_iff.mp hV).2
  have hm : (D+1)*(2*B*full γ g) ≤ 2*D*ε := by
    rw [← mul_assoc]
    exact (le_div_iff₀' (by positivity)).mp h₂
  obtain ⟨e,he,hinit⟩ := hp g
    ⟨hg.1,hg.2.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
  refine ⟨(le_div_iff₀' (by positivity)).mp h₁,e,he,?_⟩
  intro m δ hd
  obtain ⟨u,hu,hc⟩ := hinit m (δ/4) (by positivity)
  simpa only [hc] using of_first H hd hu hm

/-- The actual translated train. In particular the acoustic bound is
relative to the projected variation and vanishes for pure contacts. -/
theorem train_initial (H : Box γ D ε K) (hC : 0 ≤ C) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η B J R : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < B ∧ 1 ≤ J ∧ 0 < R ∧
    ∀ {n : ℕ} {c b : ℝ} {f : Profile} (h : TrainData n c b),
    let g := fun x => New12.train γ b h.w h.z f (x-3)
    0 < b → b ≤ η → c ≤ 1 → Near 1 (reference γ) b f →
    full γ g ∈ Icc 0 (R*b) ∧ moving γ g ∈ Icc 0 (R*b) ∧ 2*B*full γ g ≤ ρ ∧
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ m : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ a v, Start γ δ 4 K a v ∧ 8*C*mass a ≤ 1 ∧ 2*mass a ≤ 2*B*full γ g ∧
        4*acoustic a ≤ J*moving γ g ∧ (D+1+C)*(2*mass a) ≤ J*full γ g ∧
        l1 4 (slabProfile γ a 0) g ≤ e m := by
  obtain ⟨z,B,J,hz,hB,hJ,hprep⟩ := prepare H hC hρ
  obtain ⟨η,R,hη,hη',hR,hs⟩ := New12.train_scales H.gas hz
  refine ⟨η,B,J,R,hη,hη',hB,hJ,hR,?_⟩
  intro n c b f h g hb hb' hc hf
  obtain ⟨hg,hfull,hmov⟩ := hs h hb hb' hc hf
  exact ⟨hfull,hmov,hprep g hg⟩

end Glass.StartRow12

#print axioms Glass.StartRow12.of_good
#print axioms Glass.StartRow12.train_initial
