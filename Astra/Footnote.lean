import Astra.FundBounds
import Mathlib.Analysis.Complex.ExponentialBounds

open Filter Finset Real Topology
namespace Astra
noncomputable section
namespace Footnote

/-- The part of E* independent of the sieve cutoff and the residue classes. -/
def factor (k : ℕ) (A z x : ℝ) :=
  A * exp (-(log x / log z) / 3) / log x ^ (4*k)

lemma upper_Vk {k : ℕ} {C : ℝ} (hc : 0 < C)
    (hl : Tendsto (fun z : ℝ => Vk k z * log z ^ k) atTop (𝓝 (C^k))) :
    ∃ U : ℝ, 0 < U ∧ ∀ p : ℝ, 2 ≤ p → Vk k p * log p ^ k ≤ U := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds
    (show C^k < C^k + 1 by linarith)))
  refine ⟨max (C^k + 1) (log N ^ k), lt_of_lt_of_le (by positivity) (le_max_left ..), ?_⟩
  intro p hp
  by_cases hn : N ≤ p
  · exact (hN p hn).le.trans (le_max_left ..)
  have h := log_pos (show 1 < p by linarith)
  exact (mul_le_of_le_one_left (pow_pos h k).le (Vk_le _ _)).trans
    ((pow_le_pow_left₀ h.le (log_le_log (by linarith) (le_of_not_ge hn)) k).trans
      (le_max_right ..))

/-- The logarithmic cost of passing to x/p is at most two by Bernoulli. -/
lemma log_cost {k : ℕ} (hk : 2 ≤ k) {L P : ℝ} (hL : 0 < L)
    (h : 8 * (k:ℝ) * P < L) :
    L ^ (4*k) ≤ 2 * (L-P) ^ (4*k) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : P ≤ L := by
    by_contra! hh
    nlinarith
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -(P/L) by
    linarith [(div_le_one hL).mpr hp]) (4*k)
  push_cast at hb
  have hh : (4 * (k:ℝ)) * (P/L) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hL]
    linarith
  have he : 1 ≤ 2 * ((L-P)/L)^(4*k) := by
    rw [sub_div, div_self hL.ne', sub_eq_add_neg]
    linarith
  rw [div_pow, ← mul_div_assoc, one_le_div (pow_pos hL _)] at he
  exact he

lemma ratio {k : ℕ} (hk : 2 ≤ k) {A p x z : ℝ} (hA : 0 < A)
    (hz : 2 ≤ z) (hx : z ≤ x) (hp : 2 ≤ p) (hpz : p ≤ z)
    (hu : 8 * (k:ℝ) < log x / log z) :
    z ≤ x/p ∧ factor k A z (x/p) ≤ 3 * factor k A z x := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hl := log_pos (show 1 < z by linarith)
  have hpx : 0 < p := by linarith only [hp]
  have hxx : 0 < x := by linarith
  have hlog := log_le_log hpx hpz
  have h := (lt_div_iff₀ hl).mp hu
  have hy : z ≤ x/p := by
    rw [← log_le_log_iff (by linarith : 0 < z) (div_pos hxx hpx), log_div hxx.ne' hpx.ne']
    nlinarith
  refine ⟨hy,?_⟩
  have hlx := log_pos (show 1 < x by linarith)
  have hly := log_pos (show 1 < x/p by linarith)
  have hc : log x ^ (4*k) ≤ 2 * log (x/p) ^ (4*k) := by
    rw [log_div hxx.ne' hpx.ne']
    exact log_cost hk hlx ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans_lt h)
  have he : exp (-(log (x/p) / log z) / 3) ≤ 3/2 * exp (-(log x / log z) / 3) := by
    have ht : exp (1/3) ≤ 3/2 := by
      have hb := add_one_le_exp (-(1/3))
      rw [exp_neg] at hb
      have hi : 2/3 ≤ (exp (1/3))⁻¹ := by linarith
      rw [← one_div, le_div_iff₀ (exp_pos _)] at hi
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
    rw [← exp_add, exp_le_exp, log_div hxx.ne' hpx.ne', sub_div]
    linarith [(div_le_one hl).mpr hlog]
  unfold factor
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ A * (3/2 * exp (-(log x / log z) / 3)) * (2 * log (x/p) ^ (4*k)) := by gcongr
    _ = _ := by ring

/-- For the finitely many primes through k, periodicity suffices since
x exp(-u/3) dominates √x, uniformly for z ≥ 2. -/
lemma initial {k : ℕ} (hk : 2 ≤ k) {A x z : ℝ}
    (hA : period k * (2 * (4 * (k:ℝ)))^(4*k) ≤ A)
    (hz : 2 ≤ z) (hx : z ≤ x) : period k ≤ x * factor k A z x := by
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hL := log_pos hx1
  have hl : 2/3 < log z := by
    linarith [log_two_gt_d9, log_le_log (by norm_num : (0:ℝ) < 2) hz]
  have hl0 : 0 < log z := by linarith
  have hs : √x ≤ x * exp (-(log x / log z) / 3) := by
    have hu : log x / log z ≤ 3/2 * log x :=
      (div_le_iff₀ hl0).mpr (by nlinarith)
    rw [← log_le_log_iff (sqrt_pos.2 hx0) (mul_pos hx0 (exp_pos _)),
      log_sqrt hx0.le, log_mul hx0.ne' (exp_pos _).ne', log_exp]
    linarith
  have hd := period_pos k
  have hpow : log x ^ (4*k) ≤ (2 * (4 * (k:ℝ)))^(4*k) * √x := by
    have h := log_bound_pow (show 1 < √x by
      nlinarith [sq_sqrt hx0.le,sqrt_nonneg x]) (show 0 < 4*k by omega)
    push_cast at h
    calc
      _ = 2^(4*k) * log (√x) ^ (4*k) := by
        rw [← mul_pow, log_sqrt hx0.le, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      _ ≤ 2^(4*k) * ((4 * (k:ℝ))^(4*k) * √x) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [mul_pow (2:ℝ), mul_assoc]
  unfold factor
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ period k * ((2 * (4 * (k:ℝ)))^(4*k) * √x) :=
      mul_le_mul_of_nonneg_left hpow hd.le
    _ = period k * (2 * (4 * (k:ℝ)))^(4*k) * √x := by ring
    _ ≤ A * (x * exp (-(log x / log z) / 3)) :=
      mul_le_mul hA hs (sqrt_nonneg _) (by exact le_trans (by positivity) hA)
    _ = _ := by ring

/-- Express the cutoff factor using the normalized product V(p) log(p)^k. -/
lemma normalize (k : ℕ) (A x z p : ℝ) (hp : 2 ≤ p) :
    factor k A z x / (Vk k p)^4 =
      A * exp (-(log x / log z) / 3) / (Vk k p * log p ^ k)^4 /
        (log x / log p)^(4*k) := by
  have hl := log_pos (show 1 < p by linarith)
  have hv := Vk_pos k p
  unfold factor
  rw [div_pow (log x), mul_pow, ← pow_mul, Nat.mul_comm k 4]
  field_simp

/-- With the outer z fixed, vary the inner sieve cutoff y up to z. -/
def Bound (k : ℕ) (A Z y : ℝ) : Prop :=
  ∀ (a x : ℝ) (l : Bool) (R : Classes), Z ≤ x → Admissible k y R →
    |S a x y l R - x * W y R| ≤ x * W y R * (factor k A Z x / Vk k y ^ 4)

/-- Case 1 with the extra exponential factor. The same primeStep and
affine pullback as in Theorem 2 apply at both x and x/p. -/
lemma step {k p : ℕ} {Z z y A a x : ℝ} {l : Bool} {R : Classes}
    (hk2 : 2 ≤ k) (hk : k < p) (hp : p.Prime)
    (hn : p ∉ primes z) (hy : primes y = insert p (primes z))
    (hA : 0 < A) (hZ : 2 ≤ Z) (hpZ : p ≤ Z) (ih : Bound k A Z z)
    (hx : Z ≤ x) (hR : Admissible k y R) (hu : 8 * (k:ℝ) < log x / log Z) :
    |S a x y l R - x * W y R| ≤ x * W y R * (factor k A Z x / Vk k y ^ 4) := by
  obtain ⟨hx',he⟩ := ratio hk2 hA hZ hx (by exact_mod_cast hp.two_le) hpZ hu
  have hV : Vk k y = Vk k z * (1 - k / (p:ℝ)) := by
    unfold Vk
    rw [hy,filter_insert,ite_eq_left hk,prod_insert,mul_comm]
    simp [hn]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hd : (k : ℝ) / p < 1 := (div_lt_one hp').mpr (by exact_mod_cast hk)
  have old : Admissible k z R := fun q hq =>
    hR q (by rw [hy]; exact mem_insert_of_mem hq)
  have hnew := hR p (by rw [hy]; exact mem_insert_self ..)
  have hW : W y R = W z R * (1 - (R p).card / (p : ℝ)) := by
    unfold W
    rw [hy, prod_insert hn, mul_comm]
  have hS : S a x y l R = ((cross (survivors a x z l R) p (R p)).card : ℝ) := by
    change ((survivors a x y l R).card : ℝ) = _
    congr 2
    ext n
    rw [cross, mem_filter, mem_survivors, mem_survivors, hy, forall_mem_insert]
    tauto
  have hM := mul_nonneg (show 0 ≤ x by linarith) (W_nonneg old)
  rw [hV,hW,hS, ← mul_assoc x]
  have hcard : ((R p).card : ℝ) / p ≤ k / (p : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hnew.2) hp'.le
  refine (primeStep (survivors a x z l R) p (R p) hp' hM (by positivity)
    hd hcard (ih a x l R hx old) ?_).trans ?_
  · intro _ r hr
    obtain ⟨had,hw⟩ := pull_ok r hp hn old
    rw [rescale a x z l R hp.pos (mem_range.mp (hnew.1 hr))]
    have hf := ih ((a-r)/p) (x/p) l (pull p r R) hx' had
    rw [hw, div_mul_eq_mul_div] at hf
    refine hf.trans ?_
    calc
      _ ≤ x * W z R / p * (3 * factor k A Z x / Vk k z ^ 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (by positivity))
          (div_nonneg hM hp'.le)
      _ = _ := by ring
  · apply le_of_eq
    rw [mul_pow (Vk k z), div_mul_eq_div_div]
    ring

/-- For u ≤ 8k, apply Corollary 6 at p, absorbing the bounded loss
exp(u/3) and the normalized product into A. -/
lemma short_bound {k : ℕ} {A C U Z x p : ℝ}
    (hC : 0 < C) (hA : C * U^4 * exp (8 * (k:ℝ) / 3) ≤ A)
    (hp : 2 ≤ p) (hx : p ≤ x) (hv : Vk k p * log p ^ k ≤ U)
    (hu : log x / log Z ≤ 8 * (k:ℝ)) :
    C / (log x / log p)^(4*k) ≤ factor k A Z x / Vk k p ^ 4 := by
  rw [normalize k A x Z p hp]
  have hl := log_pos (show 1 < p by linarith)
  have hlx := log_pos (show 1 < x by linarith)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hvp := Vk_pos k p
  rw [le_div_iff₀ (by positivity), neg_div, exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _)]
  refine le_trans ?_ hA
  gcongr

lemma induction_bound {k : ℕ} (hk : 2 ≤ k) {A C U Z : ℝ} (hA : 0 < A)
    (hinit : period k * (2 * (4 * (k:ℝ)))^(4*k) ≤ A)
    (hC : 0 < C) (hshort : C * U^4 * exp (8 * (k:ℝ) / 3) ≤ A)
    (hU : ∀ p : ℝ, 2 ≤ p → Vk k p * log p ^ k ≤ U)
    (hcor : ∀ (a x p : ℝ) (l : Bool) (R : Classes),
      2 ≤ p → p ≤ x → Admissible k p R →
        |S a x p l R - x * W p R| ≤ x * W p R * (C / (log x / log p)^(4*k)))
    (hZ : 2 ≤ Z) : Bound k A Z Z := by
  have base (n : ℕ) (hn : n ≤ k) : Bound k A Z n := by
    intro a x l R hx hR
    have hx0 : 0 ≤ x := by linarith
    have hw := W_nonneg hR
    have hf := initial hk hinit hZ hx
    have hv := Vk_pos k n
    have hlog := log_pos (show 1 < x by linarith)
    have hfac : 0 ≤ factor k A Z x := by unfold factor; positivity
    refine (finite_error k n a x l R hx0 hR).trans ?_
    calc
      _ ≤ x * factor k A Z x * W n R :=
        mul_le_mul_of_nonneg_right ((period_mono hn).trans hf) hw
      _ = x * W n R * factor k A Z x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_div_self hfac (pow_pos hv 4) (pow_le_one₀ hv.le (Vk_le _ _))) (mul_nonneg hx0 hw)
  have transfer {y z : ℝ} (he : primes y = primes z) (ih : Bound k A Z z) :
      Bound k A Z y := by
    intro a x l R hx hR
    obtain ⟨hs,hw,_⟩ := same_primes he a x l R
    unfold Admissible at hR
    rw [he] at hR
    unfold Vk
    rw [hs,hw,he]
    exact ih a x l R hx hR
  have main (n : ℕ) (hn : (n:ℝ) ≤ Z) : Bound k A Z n := by
    induction n with
    | zero => exact base 0 (Nat.zero_le _)
    | succ n ih =>
      by_cases h : n+1 ≤ k
      · exact base _ h
      specialize ih (le_trans (by exact_mod_cast Nat.le_succ n) hn)
      by_cases hp : (n+1).Prime
      · intro a x l R hx hR
        have hp2 : (2:ℝ) ≤ (↑(n+1:ℕ):ℝ) := by exact_mod_cast hp.two_le
        by_cases hu : log x / log Z ≤ 8 * (k:ℝ)
        · exact (hcor a x _ l R hp2 (hn.trans hx) hR).trans
            (mul_le_mul_of_nonneg_left (short_bound hC hshort hp2 (hn.trans hx) (hU _ hp2) hu)
              (mul_nonneg (by linarith) (W_nonneg hR)))
        exact step hk (by omega) hp (by simp [primes_nat]) (prime_succ n hp)
          hA hZ hn ih hx hR (lt_of_not_ge hu)
      · exact transfer (composite_succ n hp) ih
  exact transfer (by simp [primes]) (main ⌊Z⌋₊ (Nat.floor_le (by linarith)))

end Footnote

/-- Footnote 3. The fundamental lemma with exponential decay. -/
theorem fundamentalLemmaExp (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a x z : ℝ) (l : Bool) (R : Classes),
      2 ≤ z → z ≤ x → Admissible k z R →
        let u := log x / log z
        |S a x z l R - x * W z R| ≤ x * W z R * (C * exp (-u / 3) / u^(4*k)) := by
  let m := max 2 k
  have hm : 2 ≤ m := le_max_left ..
  have hkm : k ≤ m := le_max_right ..
  have hm0 := hk.trans_le hkm
  obtain ⟨c,_,hc,_,hlim,_⟩ := main_k hm
  obtain ⟨D,hD,hV⟩ := lower_Vk hc hlim
  obtain ⟨U,hU,hupper⟩ := Footnote.upper_Vk hc hlim
  obtain ⟨C,hC,hcor⟩ := fundamentalLemma m hm0
  let A := max (period m * (2 * (4 * (m:ℝ)))^(4*m)) (C * U^4 * exp (8 * (m:ℝ) / 3))
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A / D^4, by positivity, ?_⟩
  intro a x z l R hz hx hR
  have had : Admissible m z R := fun q hq => ⟨(hR q hq).1,(hR q hq).2.trans hkm⟩
  have h := Footnote.induction_bound hm hA (le_max_left ..) hC (le_max_right ..)
    hupper hcor hz a x l R hx had
  have hl := log_pos (show 1 < z by linarith)
  have hu : 1 ≤ log x / log z := (one_le_div hl).mpr (log_le_log (by linarith) hx)
  have hu0 := one_pos.trans_le hu
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) (W_nonneg hR)))
  rw [Footnote.normalize m A x z z hz]
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hD.le (hV z hz) 4)) (by positivity)
    (pow_le_pow_right₀ hu (Nat.mul_le_mul_left _ hkm))

end
end Astra
