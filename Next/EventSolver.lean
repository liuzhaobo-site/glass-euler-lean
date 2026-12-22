import Next.InteractionBirth

noncomputable section
open Set
namespace Glass

inductive WaveEvent where
  | ordinary (i j : Fin 3) (x y : ℝ) (simplified : Bool)
  | crossing (e : ℝ × ℝ × ℝ) (i : Fin 3) (x : ℝ)

namespace WaveEvent
abbrev Result := (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)

def leftSize : WaveEvent → ℝ
  | ordinary _ _ x _ _ => |x|
  | crossing e _ _ => ‖e‖

def rightSize : WaveEvent → ℝ
  | ordinary _ _ _ y _ => |y|
  | crossing _ _ x => |x|

def endPoint (γ : ℝ) (p : ℝ × ℝ × ℝ) : WaveEvent → ℝ × ℝ × ℝ
  | ordinary i j x y _ => spaceWave γ j y (spaceWave γ i x p)
  | crossing e i x => spaceWave γ i x (p+e)

def predicted : WaveEvent → ℝ × ℝ × ℝ
  | ordinary i j x y _ => waveSlot i x + waveSlot j y
  | crossing _ i x => waveSlot i x

def respectsMode (a : Result) : WaveEvent → Prop
  | ordinary _ _ _ _ false => a.2 = 0
  | ordinary i j x y true => a.1 = waveSlot i x + waveSlot j y
  | crossing _ i x => a.1 = waveSlot i x

/-- New physical mass is counted sign by sign. At a crossing we charge
the whole correction to the nonphysical coordinate increment. -/
def charge (a : Result) : WaveEvent → ℝ
  | ordinary i j x y _ => strengthMass i j x y a.1 + ‖a.2‖
  | crossing e _ _ => ‖a.2-e‖

def Solves (γ C : ℝ) (p : ℝ × ℝ × ℝ) (b : WaveEvent) (a : Result) : Prop :=
  fanEnd γ p a.1 + a.2 = endPoint γ p b ∧ respectsMode a b ∧
  ‖a.1 - b.predicted‖ ≤ C * b.leftSize * b.rightSize ∧
  charge a b ≤ C * b.leftSize * b.rightSize

theorem sizes (b : WaveEvent) : 0 ≤ b.leftSize ∧ 0 ≤ b.rightSize := by
  cases b <;> simp [leftSize,rightSize,abs_nonneg]

theorem exists_solver {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∃ solve : (ℝ × ℝ × ℝ) → WaveEvent → Result,
    ∀ p ∈ K, ∀ b : WaveEvent, b.leftSize ≤ r → b.rightSize ≤ r →
      Solves γ C p b (solve p b) := by
  obtain ⟨r,C,hr,hC,H⟩ := interaction_birth hg hK
  have aux (p : ℝ × ℝ × ℝ) (b : WaveEvent) :
      ∃ a : Result, p ∈ K → b.leftSize ≤ r → b.rightSize ≤ r → Solves γ C p b a := by
    by_cases hv : p ∈ K ∧ b.leftSize ≤ r ∧ b.rightSize ≤ r
    · obtain ⟨hp,hl,hr'⟩ := hv
      cases b with
      | ordinary i j x y m =>
        obtain ⟨⟨a,ha,he,hm,_⟩,e,hf,hz,hb⟩ := (H p hp i x hl).1 j y hr'
        cases m
        · refine ⟨(a,0),fun _ _ _ => ⟨?_,rfl,he,?_⟩⟩
          · exact (add_zero _).trans ha
          · simpa only [charge,norm_zero,add_zero,leftSize,rightSize] using hm
        · refine ⟨(waveSlot i x + waveSlot j y,e),fun _ _ _ => ⟨hf,rfl,?_,?_⟩⟩
          · simp only [predicted,sub_self,norm_zero,leftSize,rightSize]
            positivity
          · simpa only [charge,hz,zero_add,leftSize,rightSize] using hb
      | crossing e i x =>
        obtain ⟨e',ha,hb,_⟩ := (H p hp i x hr').2 e hl
        refine ⟨(waveSlot i x,e'),fun _ _ _ => ⟨?_,rfl,?_,?_⟩⟩
        · have hw : fanEnd γ p (waveSlot i x) = spaceWave γ i x p := by
            fin_cases i <;> simp [waveSlot,fanEnd,spaceWave_zero hg]
          exact (congrArg (fun v => v + e') hw).trans ha.symm
        · simp only [predicted,sub_self,norm_zero,leftSize,rightSize]
          positivity
        · exact hb.trans_eq (mul_right_comm _ _ _)
    · exact ⟨0,fun hp hl hr' => (hv ⟨hp,hl,hr'⟩).elim⟩
  exact ⟨r,C,hr,hC,fun p b => (aux p b).choose,
    fun p hp b hl hr' => (aux p b).choose_spec hp hl hr'⟩

end WaveEvent
end Glass

