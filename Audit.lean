import Solution

open Real
namespace Astra

/- Theorem 1. Brun's upper bound. -/
example :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      pairs Nat.Prime x ≤ C * x / (log x)^2 := Astra.brun

/- Theorem 2. -/
example (x : ℝ) (hx : 1 < x) :
    TwoResidueBound x ((16 / log x)^2) := Astra.twoResidue x hx

/- Theorem 3. -/
example :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ x : ℝ, H < x →
      TwoResidueBound x ((7.9 * c / log (x / H))^2) := Astra.sharper

/- Corollary 4. Prime factors are counted with multiplicity. -/
example :
    ∃ C X : ℝ, 0 < C ∧ ∀ x : ℝ, X < x →
      C * x / (log x)^2 ≤ pairs seven x := Astra.almostPrimeTwins

/- Theorem 5. -/
example (k : ℕ) (hk : 0 < k) :
    ∃ ε X A B : ℝ, 0 < ε ∧ 0 < X ∧ 0 < A ∧ 0 < B ∧
      ∀ (a x : ℝ) (l : Bool) (R : Classes), X < x →
        let z := x ^ ε
        Admissible k z R →
          A * x * W z R ≤ S a x z l R ∧ S a x z l R ≤ B * x * W z R := Astra.kResidue k hk

/- Corollary 6. -/
example (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a x z : ℝ) (l : Bool) (R : Classes),
      2 ≤ z → z ≤ x → Admissible k z R →
        |S a x z l R - x * W z R| ≤
          x * W z R * (C / (log x / log z)^(4*k)) := Astra.fundamentalLemma k hk

/- Footnote 3. -/
example (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a x z : ℝ) (l : Bool) (R : Classes),
      2 ≤ z → z ≤ x → Admissible k z R →
        let u := log x / log z
        |S a x z l R - x * W z R| ≤ x * W z R * (C * exp (-u / 3) / u^(4*k)) :=
  Astra.fundamentalLemmaExp k hk

end Astra

#print axioms Astra.brun
#print axioms Astra.twoResidue
#print axioms Astra.sharper
#print axioms Astra.almostPrimeTwins
#print axioms Astra.kResidue
#print axioms Astra.fundamentalLemma
#print axioms Astra.fundamentalLemmaExp

