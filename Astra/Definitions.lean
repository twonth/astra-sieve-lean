import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
section Definitions

noncomputable section
open Real Finset
namespace Astra

abbrev Classes := ℕ → Finset ℕ

def primes (z : ℝ) := (range (⌊z⌋₊ + 1)).filter Nat.Prime

/-- Canonical representatives of the forbidden classes. -/
def Admissible (k : ℕ) (z : ℝ) (R : Classes) : Prop :=
  ∀ p ∈ primes z, R p ⊆ range p ∧ (R p).card ≤ k

/-- Both orientations of a half-open interval of length x. -/
def interval (a x : ℝ) (leftOpen : Bool) : Finset ℤ :=
  if leftOpen then Ioc ⌊a⌋ ⌊a+x⌋ else Ico ⌈a⌉ ⌈a+x⌉

def S (a x z : ℝ) (leftOpen : Bool) (R : Classes) : ℝ := by
  classical
  exact Nat.cast ((interval a x leftOpen).filter fun n =>
    ∀ p ∈ primes z, (n % (p : ℤ)).toNat ∉ R p).card

def W (z : ℝ) (R : Classes) : ℝ :=
  ∏ p ∈ primes z, (1 - ((R p).card : ℝ) / p)

def V (z : ℝ) : ℝ :=
  ∏ p ∈ (primes z).erase 2, (1 - 2 / (p : ℝ))

def c : ℝ :=
  2 * exp (-eulerMascheroniConstant) *
    √(∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1)

def pairs (P : ℕ → Prop) (x : ℝ) : ℝ := by
  classical
  exact Nat.cast ((Icc 1 ⌊x⌋₊).filter fun n => P n ∧ P (n+2)).card

def seven (n : ℕ) := n.primeFactorsList.length ≤ 7

def TwoResidueBound (x b : ℝ) : Prop :=
  ∀ (a z : ℝ) (l : Bool) (R : Classes), 2 ≤ z → Admissible 2 z R →
    |S a x z l R - x * W z R| ≤ x * W z R * (b / V z)^4

end Astra
end
end Definitions
