import Paper.Sections.BeforeEntry
import Paper.Sections.EarlyTarget

/-! §9.1. Parametrize the earlier entering targets by their first
entry class and their designated principal wave. -/
noncomputable section
open Set
namespace Glass

variable {γ c b H : ℝ} {H₀ φ : ℝ → ℝ} {L N n : ℕ}
    {κ ν : Type} [Fintype κ] [Fintype ν]
    {J : Finset (Fin L)} {tag : CellTag (Fin L) N n}
    {F : MeshRun (Fin L) κ ν N n H} {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
    {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
    {y : ν → ℝ} {O S : Finset κ} [Nonempty (↥S)]

abbrev EarlyLabels (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (S : Finset κ) [Nonempty (↥S)] (tag : CellTag (Fin L) N n) (j : Fin (n+1)) :=
  {q : Fin (n+1) × Fin (10*N) // q.1 < j ∧
    Entered (groupWeight H₀ (meshWidth 0 N) (fun l => F.a.X l 0))
      (waveInside (fun v : S => F.d.X v) H j.val F.a.X) (tag q.1 q.2) H}

def earlyClass (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (S : Finset κ) [Nonempty (↥S)] (tag : CellTag (Fin L) N n) (j : Fin (n+1))
    (q : EarlyLabels F H₀ S tag j) : Finset (Fin L) :=
  entryClass H (groupWeight H₀ (meshWidth 0 N) (fun l => F.a.X l 0))
    (waveInside (fun v : S => F.d.X v) H j.val F.a.X) (tag q.val.1 q.val.2)

theorem AllPass.principal_generation (ha : AllPass γ J tag W F r i y O φ)
    (hb : 0 < b) {k m : Fin (n+1)} {u v : Fin (10*N)}
    (he : i k u = i m v) : k = m := by
  have hm : b / 4^k.val = b / 4^m.val := by rw [← ha.mass k u,he,ha.mass m v]
  have h := (div_eq_div_iff (by positivity) (by positivity)).mp hm
  exact Fin.ext ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 4)).injective
    (mul_left_cancel₀ hb.ne' h.symm))

theorem AllPass.early_injective (ha : AllPass γ J tag W F r i y O φ)
    (hi : F.Seeded J z tag) (hz : F.update J c b = z)
    (hp : PrincipalTable F i S) (hc : IsCutProfile H₀)
    (hs : SharedSpeed F.a H₀ (meshWidth 0 N)) (hb : 0 < b)
    (hsep : ∀ t ∈ Icc 0 H, ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
      (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t)
    (j : Fin (n+1)) :
    Function.Injective (fun q : EarlyLabels F H₀ S tag j =>
      (earlyClass F H₀ S tag j q, i q.val.1 q.val.2)) := by
  rintro ⟨⟨k,u⟩,hkj,hu⟩ ⟨⟨m,v⟩,hmj,hv⟩ he
  change (entryClass _ _ _ (tag k u), i k u) = (entryClass _ _ _ (tag m v), i m v) at he
  obtain ⟨hclass,hwave⟩ := Prod.mk.inj he
  have hkm := ha.principal_generation hb hwave
  subst m
  have ht (s : Fin (10*N)) := (ha.mesh.target (tag k s) ((hi.covers _).mpr ⟨k,s,rfl⟩)).1
  have hw := ha.mesh.small.1
  have hH := (ht u).1.trans (ht u).2
  have sys := wave_entry_system (D := fun a : S => F.d.X a) (K := fun a : S => F.d.A a)
    (j := j.val) hH hc hw (fun a => F.d.lip a)
    (fun a => (ha.mesh.right a).1) F.a.lip (fun l => (ha.mesh.left l).1)
  have eq := (sys.class_eq_iff hu hv).mp hclass
  let T := firstEntry H (groupWeight H₀ (meshWidth 0 N) (fun l => F.a.X l 0))
    (waveInside (fun a : S => F.d.X a) H j.val F.a.X) (tag k u)
  have hT : T ∈ Icc 0 H := (sys.first_least (right_mem_Icc.mpr hH) hu).1.1
  have hsub : Icc 0 T ⊆ Icc 0 H := Icc_subset_Icc_right hT.2
  have hd (s : Fin (10*N)) := ha.before_entry hi hz hp hc hkj s
    (fun a => hsep _ (ht s) a ⟨i k s,hp.principal k s⟩)
  have htu : F.τ (tag k u) ∈ Icc 0 T := ⟨(ht u).1,(hd u hu).le⟩
  have htv : F.τ (tag k v) ∈ Icc 0 T := ⟨(ht v).1,((hd v hv).trans_eq eq.1.symm).le⟩
  have hmono (l) : MonotoneOn (F.a.X l) (Icc 0 T) := by
    intro s ha' t hb' hst
    linarith [(acoustic_secants (F.a.lip l) (ha.mesh.left l).1 (hsub ha') (hsub hb') hst).1]
  have hanti : AntitoneOn (F.d.X (i k u)) (Icc 0 T) := by
    intro s ha' t hb' hst
    linarith [(acoustic_secants (F.d.lip (i k u)) (ha.mesh.right _).1 (hsub ha') (hsub hb') hst).2]
  have hhit (s : Fin (10*N)) :=
    ((F.fixed z hi.initial hz).1 (tag k s)).trans ((ha.site k s).trans (ha.hit k s).symm)
  have hB : L * meshWidth 0 N ^ 2 * meshWidth 0 N ^ 2 < meshWidth 0 N := by
    linarith only [hw,mul_le_mul_of_nonneg_right hs.2.1 hw.le]
  have hdist := early_hit_distance (X := F.a.X) hc hw hs.1 le_rfl hB eq.2
    (fun s hst h => F.a.group_spacing hc hw (hsub hst) h (hs.2.2 _ _))
    (hmono _) (hmono _) hanti htu htv (hhit u) (by rw [hwave]; exact hhit v)
  rw [ha.hit k u,hwave,ha.hit k v] at hdist
  have huv : u = v := by
    by_contra hn
    exact hdist.not_ge (meshCenter_separated (by omega) u v hn)
  exact Subtype.ext (Prod.ext rfl huv)

/-- Retain the principal subtype so that ordinary launches do not
inflate the cardinality in the estimate of the squared masses. -/
theorem AllPass.early_principal_injective (ha : AllPass γ J tag W F r i y O φ)
    (hi : F.Seeded J z tag) (hz : F.update J c b = z)
    (hp : PrincipalTable F i S) (hc : IsCutProfile H₀)
    (hs : SharedSpeed F.a H₀ (meshWidth 0 N)) (hb : 0 < b)
    (hsep : ∀ t ∈ Icc 0 H, ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
      (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t)
    (j : Fin (n+1)) :
    Function.Injective (fun q : EarlyLabels F H₀ S tag j =>
      (earlyClass F H₀ S tag j q, (⟨i q.val.1 q.val.2,hp.principal _ _⟩ : S))) := by
  intro a b he
  have hfst := congrArg Prod.fst he
  have hsnd := congrArg Subtype.val (congrArg Prod.snd he)
  exact ha.early_injective hi hz hp hc hs hb hsep j
    (a₁ := a) (a₂ := b) (Prod.ext hfst hsnd)

end Glass
