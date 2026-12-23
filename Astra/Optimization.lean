import Astra.Applications

open Real Filter Finset Topology
namespace Astra
noncomputable section
namespace Optimization

/-- Growth of the error for exponent r. We use the non-strict consequence
of Bernoulli since that is what the induction requires. -/
lemma growth {r d w : ℝ} (hr : 2 < r) (hd : 0 ≤ d) (hlt : d < 1) (hw : w ≤ d) :
    1 + (r-1)*d ≤ (1-w) / (1-d)^r := by
  have h := sub_pos.mpr hlt
  have hi : 1+d ≤ (1-d)⁻¹ := by
    rw [← one_div,le_div_iff₀ h]
    nlinarith [sq_nonneg d]
  calc
    _ ≤ (1+d)^(r-1) := one_add_mul_self_le_rpow_one_add (by linarith) (by linarith)
    _ ≤ ((1-d)⁻¹)^(r-1) := rpow_le_rpow (by positivity) hi (by linarith)
    _ = (1-d) / (1-d)^r := by
      rw [inv_rpow h.le, rpow_sub h, rpow_one, inv_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma primeStep {r : ℝ} (hex : 2 < r) (T : Finset ℤ) (p : ℕ) (s : Finset ℕ)
    {M E d : ℝ} (hp : 0 < (p : ℝ)) (hM : 0 ≤ M)
    (hd : 0 ≤ d) (hlt : d < 1) (hr : (s.card : ℝ) / p ≤ d)
    (ih : |(T.card : ℝ) - M| ≤ E)
    (small : E < M → ∀ a ∈ s, |removed T p a - M / p| ≤ (r-1) * E / p) :
    |((cross T p s).card : ℝ) - M * (1 - (s.card : ℝ) / p)| ≤
      E * ((1 - (s.card : ℝ) / p) / (1-d)^r) := by
  have hr1 : 0 < r-1 := by linarith
  have hE := (abs_nonneg _).trans ih
  have count : 0 ≤ (T.card : ℝ) - ∑ a ∈ s, removed T p a := by
    rw [← subtraction]
    positivity
  have mono : 0 ≤ ∑ a ∈ s, removed T p a :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have budget : M ≤ E → (s.card : ℝ) * (M / p) ≤ (r-1)*d*E := by
    intro h
    calc
      _ = s.card / (p : ℝ) * M := by ring
      _ ≤ d * E := by gcongr
      _ ≤ (r-1)*d*E := by nlinarith [mul_nonneg (show 0 ≤ r-2 by linarith) (mul_nonneg hd hE)]
  have step := sieveStep s (removed T p) ih count mono (div_nonneg hM hp.le)
    (by positivity) budget (fun h => ⟨(r-1) * E / p, by
      calc
        _ = s.card / (p : ℝ) * ((r-1) * E) := by ring
        _ ≤ d * ((r-1) * E) := by gcongr
        _ = _ := by ring, small h⟩)
  rw [subtraction, show M * (1 - (s.card : ℝ) / p) = M - s.card * (M / p) by ring]
  exact step.trans (by
    convert mul_le_mul_of_nonneg_left (growth hex hd hlt hr) hE using 1
    ring)

/-- The induction hypothesis with variable real exponent r. -/
def Estimate (r : ℝ) (k : ℕ) (H : ℝ) (b : ℝ → ℝ) (z v : ℝ) : Prop :=
  ∀ (a x : ℝ) (l : Bool) (R : Classes), H < x → Admissible k z R →
    |S a x z l R - x * W z R| ≤ x * W z R * (b x / v)^r

/-- Reuse the affine change of variables from Theorem 2. Only Case 1
needs the estimate at the shorter length. -/
lemma advance {r : ℝ} (hr : 2 < r) {k p : ℕ} {z y v H : ℝ} {b : ℝ → ℝ}
    (hH : 0 ≤ H) (hv : 0 < v) (hp : p.Prime) (hk : k < p)
    (hn : p ∉ primes z) (hy : primes y = insert p (primes z))
    (hbpos : ∀ x, H < x → 0 < b x)
    (ih : Estimate r k H b z v)
    (ratio : ∀ x, H < x → b x < v →
      H < x / p ∧ (b (x / p))^r ≤ (r-1) * (b x)^r) :
    Estimate r k H b y (v * (1 - k / (p : ℝ))) := by
  intro a x l R hx hR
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
  have hM := mul_nonneg (hH.trans hx.le) (W_nonneg old)
  rw [hW,hS, ← mul_assoc x]
  have hcard : ((R p).card : ℝ) / p ≤ k / (p : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hnew.2) hp'.le
  refine (primeStep hr (survivors a x z l R) p (R p) hp' hM (by positivity)
    hd hcard (ih a x l R hx old) ?_).trans ?_
  · intro hsmall a₀ ha₀
    have hb : b x < v := by
      by_contra! h
      have hu := one_le_rpow ((one_le_div hv).mpr h) (show 0 ≤ r by linarith)
      exact (not_le.mpr hsmall) (le_mul_of_one_le_right hM hu)
    obtain ⟨hx',he⟩ := ratio x hx hb
    obtain ⟨had,hw⟩ := pull_ok a₀ hp hn old
    rw [rescale a x z l R hp.pos (mem_range.mp (hnew.1 ha₀))]
    have hf := ih ((a-a₀)/p) (x/p) l (pull p a₀ R) hx' had
    rw [hw, div_mul_eq_mul_div] at hf
    refine hf.trans ?_
    rw [div_rpow (hbpos _ hx').le hv.le, div_rpow (hbpos _ hx).le hv.le]
    calc
      _ ≤ x * W z R / p * (((r-1) * b x ^ r) / v ^ r) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (by positivity))
          (div_nonneg hM hp'.le)
      _ = _ := by ring
  · apply le_of_eq
    rw [div_rpow (hbpos _ hx).le (mul_pos hv (sub_pos.mpr hd)).le,
      mul_rpow hv.le (sub_pos.mpr hd).le, div_mul_eq_div_div,
      div_rpow (hbpos _ hx).le hv.le]
    ring

/-- In Case 1 the product bound forces log p < t log(x/H). -/
lemma ratio_general {r : ℝ} (hr : 2 < r) {k : ℕ} {A H v t p x : ℝ}
    (_hk : 0 < k) (hA : 0 < A) (hH : 0 < H) (hv : 0 < v)
    (ht : 0 < t) (ht' : t < 1) (hpow : ((1/(1-t))^k)^r ≤ r-1)
    (hp : 1 < p) (hbound : v * log p ^ k ≤ A * t^k)
    (hx : H < x) (hb : B k A H x < v) :
    H < x/p ∧ B k A H (x/p)^r ≤ (r-1) * B k A H x ^r := by
  have hL := log_pos ((one_lt_div hH).mpr hx)
  have hp0 : 0 < p := by linarith
  have hx0 := hH.trans hx
  have hlog := log_pos hp
  unfold B at *
  have he := (div_lt_iff₀ (pow_pos hL k)).mp hb
  have hsmall : log p < t * log (x/H) := by
    by_contra! hh
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh k) hv.le
    rw [mul_pow] at hu
    nlinarith [mul_lt_mul_of_pos_right he (pow_pos ht k)]
  have hdiff : (1-t)*log (x/H) ≤ log (x/p/H) := by
    rw [div_right_comm, log_div (by positivity) hp0.ne']
    linarith
  have ha := sub_pos.mpr ht'
  have hu := (mul_pos ha hL).trans_le hdiff
  constructor
  · exact (one_lt_div hH).mp ((log_pos_iff (by positivity)).mp hu)
  · have hq : B k A H (x/p) ≤ B k A H x * (1/(1-t))^k := by
      unfold B
      rw [div_pow, one_pow, div_mul_div_comm, mul_one, ← mul_pow, mul_comm (log _)]
      exact div_le_div_of_nonneg_left hA.le (by positivity) (by gcongr)
    have h₁ : 0 ≤ B k A H (x/p) := by unfold B; positivity
    have h₂ : 0 ≤ B k A H x := by unfold B; positivity
    have h₃ := rpow_le_rpow h₁ hq (show 0 ≤ r by linarith)
    rw [mul_rpow h₂ (by positivity), mul_comm] at h₃
    exact h₃.trans (mul_le_mul_of_nonneg_right hpow (by positivity))

/-- The CRT bound is absorbed since x times the logarithmic factor tends
to infinity for every fixed real exponent. -/
lemma error_limit (k : ℕ) (r : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun x : ℝ => x * (A / log x ^ k)^r) atTop atTop := by
  have h := ((tendsto_exp_div_rpow_atTop ((k:ℝ)*r)).comp tendsto_log_atTop).const_mul_atTop
    (rpow_pos_of_pos hA r)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hl := log_pos hx
  simp only [Function.comp_apply, exp_log (show 0 < x by linarith), rpow_natCast_mul hl.le,
    div_rpow hA.le (pow_pos hl k).le]
  ring

lemma initial {r : ℝ} (hr : 2 < r) {k : ℕ} (N : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ n : ℕ, n ≤ N → Estimate r k H (B k A H) n (Vk k n) := by
  obtain ⟨X,hX⟩ := Filter.eventually_atTop.1
    ((error_limit k r hA).eventually_ge_atTop (period N))
  let H := max 1 X
  have hH : 1 ≤ H := le_max_left ..
  have hH0 : 0 < H := one_pos.trans_le hH
  refine ⟨H,hH,?_⟩
  intro n hn a x l R hx hR
  have hx0 := hH0.trans hx
  have hl := log_pos ((one_lt_div hH0).mpr hx)
  have hlog := log_le_log (div_pos hx0 hH0) (div_le_self hx0.le hH)
  have hlx := hl.trans_le hlog
  have hb : A / log x ^ k ≤ B k A H x / Vk k n := by
    calc
      _ ≤ B k A H x := div_le_div_of_nonneg_left hA.le (pow_pos hl k)
        (pow_le_pow_left₀ hl.le hlog k)
      _ ≤ _ := le_div_self (by unfold B; positivity) (Vk_pos _ _) (Vk_le _ _)
  have hw := W_nonneg hR
  refine (finite_error k n a x l R hx0.le hR).trans ?_
  calc
    _ ≤ period N * W n R := mul_le_mul_of_nonneg_right (period_mono hn) hw
    _ ≤ (x * (A / log x ^ k)^r) * W n R :=
      mul_le_mul_of_nonneg_right (hX x ((le_max_right 1 X).trans hx.le)) hw
    _ = x * W n R * (A / log x ^ k)^r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hb (by linarith))
      (mul_nonneg hx0.le hw)

lemma uniform_estimate {r : ℝ} (hr : 2 < r) {k : ℕ} (hk : 0 < k) {t A : ℝ} (hA : 0 < A)
    (ht : 0 < t) (ht' : t < 1) (hpow : ((1/(1-t))^k)^r ≤ r-1)
    (N : ℕ) (hN : k ≤ N)
    (hlim : ∀ n : ℕ, N ≤ n → Vk k n * log ((n:ℝ)+1)^k ≤ A * t^k) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ z : ℝ, Estimate r k H (B k A H) z (Vk k z) := by
  obtain ⟨H,hH,hinit⟩ := initial hr N hA
  have hH0 : 0 < H := by linarith
  have main (n : ℕ) : Estimate r k H (B k A H) n (Vk k n) := by
    induction n with
    | zero => exact hinit 0 (Nat.zero_le _)
    | succ n ih =>
      by_cases hn : n+1 ≤ N
      · exact hinit _ hn
      by_cases hp : (n+1).Prime
      · have hy := prime_succ n hp
        have hkp : k < n+1 := by omega
        have he : Vk k ↑(n+1:ℕ) = Vk k n * (1 - k / (↑(n+1:ℕ):ℝ)) := by
          unfold Vk
          rw [hy,filter_insert, ite_eq_left hkp,prod_insert,mul_comm]
          simp [primes_nat]
        rw [he]
        have hpos (x : ℝ) (hx : H < x) : 0 < B k A H x := by
          have hl := log_pos ((one_lt_div hH0).mpr hx)
          unfold B
          positivity
        apply advance hr hH0.le (Vk_pos _ _) hp hkp (by simp [primes_nat]) hy hpos ih
        intro x hx hb
        apply ratio_general hr hk hA hH0 (Vk_pos _ _) ht ht' hpow
          (by exact_mod_cast hp.one_lt) _ hx hb
        rw [Nat.cast_succ]
        exact hlim n (by omega)
      · have he := composite_succ n hp
        intro a x l R hx hR
        obtain ⟨hs,hw,_⟩ := same_primes he a x l R
        unfold Admissible at hR
        rw [he] at hR
        unfold Vk
        rw [hs,hw,he]
        exact ih a x l R hx hR
  refine ⟨H,hH,?_⟩
  intro z a x l R hx hR
  have he : primes z = primes (⌊z⌋₊:ℝ) := by simp [primes]
  obtain ⟨hs,hw,_⟩ := same_primes he a x l R
  unfold Admissible at hR
  rw [he] at hR
  unfold Vk
  rw [hs,hw,he]
  exact main _ a x l R hx hR


/-- The strict margin required for Case 1, in logarithmic form. -/
lemma margin {k : ℕ} (hk : 0 < k) {t r : ℝ} (hr : 2 < r)
    (ht : t < 1 - exp (-(log (r-1) / (r*k)))) :
    ((1/(1-t))^k)^r < r-1 := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r-1 := by linarith
  have he : exp (-(log (r-1) / (r*k))) < 1-t := by linarith
  have ht1 := (exp_pos _).trans he
  have h := log_lt_log (exp_pos _) he
  rw [log_exp] at h
  have h' := (lt_div_iff₀ (by positivity : 0 < r*k)).mp (neg_lt.mp h)
  rw [← log_lt_log_iff (by positivity) hr1, log_rpow (by positivity),
    log_pow, log_div one_ne_zero ht1.ne', log_one]
  linarith

/-- Choose ε < 1/a < t below the limiting threshold. The shifted product
limit gives log p / log(x/H) ≤ t in Case 1, uniformly beyond N. -/
theorem variableExponent (k : ℕ) (hk : 0 < k) (r ε : ℝ) (hr : 2 < r)
    (he : 0 < ε) (he' : ε < 1 - exp (-(log (r-1) / (r*k)))) :
    ∃ X A D : ℝ, 0 < X ∧ 0 < A ∧ 0 < D ∧
      ∀ (a x : ℝ) (l : Bool) (R : Classes), X < x →
        let z := x ^ ε
        Admissible k z R →
          A * x * W z R ≤ S a x z l R ∧ S a x z l R ≤ D * x * W z R := by
  obtain ⟨t,het,ht⟩ := exists_between he'
  obtain ⟨s,hes,hst⟩ := exists_between het
  have hs := he.trans hes
  have ht0 := he.trans het
  have ht1 : t < 1 := by linarith [exp_pos (-(log (r-1) / (r*k)))]
  let a := 1/s
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨C,hC,hlim⟩ := Vk_limit k hk
  have h : C < (a*C)*t := by
    unfold a
    rw [one_div, mul_assoc, inv_mul_eq_div, lt_div_iff₀ hs]
    nlinarith
  have hh := pow_lt_pow_left₀ h hC.le hk.ne'
  rw [mul_pow] at hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((shifted hlim).eventually (gt_mem_nhds hh))
  obtain ⟨H,hH,hm⟩ := uniform_estimate hr hk (A := (a*C)^k)
    (by positivity) ht0 ht1 (margin hk hr ht).le (max N k) (le_max_right ..)
    (fun n hn => (hN n ((le_max_left _ _).trans hn)).le)
  have hl := real_limit (Vk_floor k) (Vk_pos k) hlim
  have hH0 : 0 < H := by linarith
  have hr0 : 0 < r := by linarith
  have hu := ratio_limit (A := a*C) hH0 (a := 0) le_rfl he hC hl
  have hlimit := hu.rpow_const (p := r) (Or.inr hr0.le)
  have eq : a*C*ε/C = ε/s := by unfold a; field_simp
  rw [eq] at hlimit
  have hb : ((ε/s)^k)^r < 1 := rpow_lt_one (by positivity)
    (pow_lt_one₀ (by positivity) ((div_lt_one hs).mpr hes) hk.ne') hr0
  obtain ⟨δ,hδ,hδ'⟩ := exists_between hb
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlimit.eventually (gt_mem_nhds hδ))
  refine ⟨max N H,1-δ,1+δ,hH0.trans_le (le_max_right ..),by linarith,by positivity,?_⟩
  intro a x l R hx z hR
  obtain ⟨hn,hh⟩ := max_lt_iff.mp hx
  have h := hN x hn.le
  simp only [add_zero] at h
  rw [mul_assoc,mul_assoc (1+δ)]
  exact comparable (mul_nonneg (hH0.trans hh).le (W_nonneg hR))
    (hm z a x l R hh hR) h.le


lemma root_exists : ∃ ξ : ℝ, 1 < ξ ∧ ξ * log ξ = ξ + 1 := by
  let f := fun x : ℝ => x * log x - (x + 1)
  have he : 1 < exp 2 := one_lt_exp_iff.mpr (by norm_num)
  have hc : ContinuousOn f (Set.Icc 1 (exp 2)) := by
    have hl : ContinuousOn log (Set.Icc 1 (exp 2)) :=
      continuousOn_log.mono (fun x hx => ne_of_gt (one_pos.trans_le hx.1))
    exact (continuousOn_id.mul hl).sub (continuousOn_id.add continuousOn_const)
  have h : (0:ℝ) ∈ Set.Icc (f 1) (f (exp 2)) := by
    simp only [f, Set.mem_Icc, log_one, log_exp]
    constructor <;> linarith
  obtain ⟨ξ,hξ,hf⟩ := intermediate_value_Icc he.le hc h
  change ξ * log ξ - (ξ + 1) = 0 at hf
  refine ⟨ξ,lt_of_le_of_ne hξ.1 ?_, sub_eq_zero.mp hf⟩
  rintro rfl
  norm_num at hf

/-- The strict tangent inequality for log at ξ gives the global maximum,
including the equality case, in one step. -/
lemma maximum {ξ : ℝ} (hξ : 1 < ξ) (he : ξ * log ξ = ξ + 1)
    {r : ℝ} (hr : 2 < r) (hne : r ≠ ξ+1) :
    log (r-1) / r < 1/ξ := by
  have hx : 0 < ξ := by linarith
  have hr1 : 0 < r-1 := by linarith
  have ht := log_lt_sub_one_of_pos (div_pos hr1 hx)
    (show (r-1)/ξ ≠ 1 from fun h => hne (by linarith [(div_eq_one_iff_eq hx.ne').mp h]))
  rw [log_div hr1.ne' hx.ne',lt_sub_iff_add_lt,lt_div_iff₀ hx] at ht
  rw [div_lt_div_iff₀ (by linarith : 0 < r) hx]
  nlinarith

lemma at_root {ξ : ℝ} (hξ : 1 < ξ) (he : ξ * log ξ = ξ + 1) :
    log (ξ+1-1) / (ξ+1) = 1/ξ := by
  rw [add_sub_cancel_right, div_eq_div_iff (by linarith) (by linarith)]
  linarith

lemma unique {ξ y : ℝ} (hξ : 1 < ξ) (he : ξ * log ξ = ξ + 1)
    (hy : 1 < y) (hey : y * log y = y + 1) : y = ξ := by
  by_contra h
  have h₁ := maximum hξ he (r := y+1) (by linarith) (by intro e; apply h; linarith)
  have h₂ := maximum hy hey (r := ξ+1) (by linarith) (by intro e; apply h; linarith)
  rw [at_root hy hey] at h₁
  rw [at_root hξ he] at h₂
  exact (lt_asymm h₁ h₂)

lemma threshold_limit {ξ : ℝ} (hξ : 1 < ξ) :
    Tendsto (fun k : ℕ => (1 - exp (-1/(ξ*k))) / (1/(ξ*k))) atTop (𝓝 1) := by
  have hx : 0 < ξ := by linarith
  have h : Tendsto (fun k : ℕ => -1/(ξ*k)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [neg_div,one_div, neg_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hx)).neg
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
      exact div_ne_zero (by norm_num) (by positivity)
  have hd := (hasDerivAt_exp 0).tendsto_slope_zero.comp h
  rw [exp_zero] at hd
  apply hd.congr
  intro k
  simp only [Function.comp_apply, zero_add, smul_eq_mul, neg_div, inv_neg]
  ring

end Optimization

/-- The unique parameter, strict maximum and large-k asymptotic in the remark. -/
theorem optimalParameter :
    ∃ ξ : ℝ, 1 < ξ ∧ ξ * log ξ = ξ + 1 ∧
      (∀ y : ℝ, 1 < y → y * log y = y + 1 → y = ξ) ∧
      log ξ / (ξ+1) = 1/ξ ∧
      (∀ r : ℝ, 2 < r → r ≠ ξ+1 → log (r-1) / r < 1/ξ) ∧
      Tendsto (fun k : ℕ => (1 - exp (-1/(ξ*k))) / (1/(ξ*k))) atTop (𝓝 1) := by
  obtain ⟨ξ,hξ,he⟩ := Optimization.root_exists
  exact ⟨ξ,hξ,he,fun _ => Optimization.unique hξ he,by simpa using Optimization.at_root hξ he,
    fun _ => Optimization.maximum hξ he,Optimization.threshold_limit hξ⟩

/-- Theorem 5 with any positive exponent strictly below the optimized limit. -/
theorem kResidueOptimized (k : ℕ) (hk : 0 < k) (ξ ε : ℝ)
    (hξ : 1 < ξ) (he : ξ * log ξ = ξ + 1)
    (hε : 0 < ε) (hbound : ε < 1 - exp (-1/(ξ*k))) :
    ∃ X A D : ℝ, 0 < X ∧ 0 < A ∧ 0 < D ∧
      ∀ (a x : ℝ) (l : Bool) (R : Classes), X < x →
        let z := x ^ ε
        Admissible k z R →
          A * x * W z R ≤ S a x z l R ∧ S a x z l R ≤ D * x * W z R := by
  apply Optimization.variableExponent k hk (ξ+1) ε (by linarith) hε
  rw [← div_div, Optimization.at_root hξ he]
  simpa only [div_div,neg_div] using hbound

end
end Astra
