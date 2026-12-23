import Astra.Definitions

open Real
namespace Astra

/-- Theorem 1. Brun's upper bound. -/
theorem brun :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      pairs Nat.Prime x ≤ C * x / (log x)^2 := by sorry

/-- Theorem 2. -/
theorem twoResidue (x : ℝ) (hx : 1 < x) :
    TwoResidueBound x ((16 / log x)^2) := by sorry

/-- Theorem 3. -/
theorem sharper :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ x : ℝ, H < x →
      TwoResidueBound x ((7.9 * c / log (x / H))^2) := by sorry

/-- Corollary 4. Prime factors are counted with multiplicity. -/
theorem almostPrimeTwins :
    ∃ C X : ℝ, 0 < C ∧ ∀ x : ℝ, X < x →
      C * x / (log x)^2 ≤ pairs seven x := by sorry

/-- Theorem 5. -/
theorem kResidue (k : ℕ) (hk : 0 < k) :
    ∃ ε X A B : ℝ, 0 < ε ∧ 0 < X ∧ 0 < A ∧ 0 < B ∧
      ∀ (a x : ℝ) (l : Bool) (R : Classes), X < x →
        let z := x ^ ε
        Admissible k z R →
          A * x * W z R ≤ S a x z l R ∧ S a x z l R ≤ B * x * W z R := by sorry

/-- Corollary 6. -/
theorem fundamentalLemma (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a x z : ℝ) (l : Bool) (R : Classes),
      2 ≤ z → z ≤ x → Admissible k z R →
        |S a x z l R - x * W z R| ≤
          x * W z R * (C / (log x / log z)^(4*k)) := by sorry

/-- Footnote 3. Exponential improvement of Corollary 6. -/
theorem fundamentalLemmaExp (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a x z : ℝ) (l : Bool) (R : Classes),
      2 ≤ z → z ≤ x → Admissible k z R →
        let u := log x / log z
        |S a x z l R - x * W z R| ≤ x * W z R * (C * exp (-u / 3) / u^(4*k)) := by sorry

open Filter Topology

/-- The remark after Theorem 5. The optimal parameter and the limiting cutoff. -/
theorem optimalParameter :
    ∃ ξ : ℝ, 1 < ξ ∧ ξ * log ξ = ξ + 1 ∧
      (∀ y : ℝ, 1 < y → y * log y = y + 1 → y = ξ) ∧
      log ξ / (ξ+1) = 1/ξ ∧
      (∀ r : ℝ, 2 < r → r ≠ ξ+1 → log (r-1) / r < 1/ξ) ∧
      Tendsto (fun k : ℕ => (1 - exp (-1/(ξ*k))) / (1/(ξ*k))) atTop (𝓝 1) := by sorry

/-- The remark after Theorem 5. The optimized sieve. -/
theorem kResidueOptimized (k : ℕ) (hk : 0 < k) (ξ ε : ℝ)
    (hξ : 1 < ξ) (he : ξ * log ξ = ξ + 1)
    (hε : 0 < ε) (hbound : ε < 1 - exp (-1/(ξ*k))) :
    ∃ X A D : ℝ, 0 < X ∧ 0 < A ∧ 0 < D ∧
      ∀ (a x : ℝ) (l : Bool) (R : Classes), X < x →
        let z := x ^ ε
        Admissible k z R →
          A * x * W z R ≤ S a x z l R ∧ S a x z l R ≤ D * x * W z R := by sorry

end Astra
