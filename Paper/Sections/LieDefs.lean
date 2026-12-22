import Paper.Sections.Characteristics
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
open Real
namespace Glass

abbrev GasMatrix := Matrix (Fin 3) (Fin 3) ℝ

def triGroup (h t s : ℝ) : GasMatrix := !![h,t,0; 0,1,0; 0,0,s]
def triLie (r t s : ℝ) : GasMatrix := !![r,t,0; 0,0,0; 0,0,s]
def gasMatrix (γ q v S : ℝ) : GasMatrix :=
  triGroup (gasH γ q S) (√γ*v) (exp S)

def exprelG : ℝ → ℝ := dslope exp 0

def gasLogH (γ b : ℝ) := alpha γ*b + beta γ * jump γ b
def shockRelative (γ ε m : ℝ) : GasMatrix :=
  let b := -ε*m
  triGroup (exp (gasLogH γ b)) (ε * (exp b - 1) / chi γ b) (exp (jump γ b))

def shockFieldS (γ ε m : ℝ) := -ε * dslope (jump γ) 0 m
def shockFieldV (γ ε m : ℝ) :=
  let b := -ε*m
  (-exprelG b) / chi γ b / exprelG (gasLogH γ b)

def gasGenerator (γ r s t : ℝ) : GasMatrix := triLie (alpha γ*r+beta γ*s) t s
def shockField (γ ε m : ℝ) : GasMatrix :=
  gasGenerator γ (-ε) (shockFieldS γ ε m) (shockFieldV γ ε m)
end Glass
