import Astra.Analytic
open Filter Real Finset Topology
namespace Astra
noncomputable section

lemma quad_error (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    1-k*u ≤ (1-u)^k ∧ (1-u)^k ≤ 1-k*u+(k:ℝ)^2*u^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    constructor
    · apply le_trans _ (mul_le_mul_of_nonneg_right ih.1 (sub_nonneg.mpr hu'))
      nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) (sq_nonneg u)]
    · apply le_trans (mul_le_mul_of_nonneg_right ih.2 (sub_nonneg.mpr hu')) _
      nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) (sq_nonneg u),
        mul_nonneg (sq_nonneg (k:ℝ)) (pow_nonneg hu 3)]

def factor (k p : ℕ) : ℝ :=
  if p.Prime then (if k < p then 1 - k/(p:ℝ) else 1) / (1 - 1/(p:ℝ))^k else 1

lemma factor_pos (k p : ℕ) : 0 < factor k p := by
  unfold factor
  split_ifs with h h'
  · have hp : 0 < (p:ℝ) := by exact_mod_cast h.pos
    exact div_pos (sub_pos.mpr ((div_lt_one hp).mpr (by exact_mod_cast h')))
      (pow_pos (sub_pos.mpr ((div_lt_one hp).mpr (by exact_mod_cast h.one_lt))) _)
  · have hp : 0 < (p:ℝ) := by exact_mod_cast h.pos
    exact div_pos one_pos (pow_pos (sub_pos.mpr ((div_lt_one hp).mpr (by exact_mod_cast h.one_lt))) _)
  · norm_num

lemma factor_sum (k : ℕ) : Summable (fun p => log (factor k p)) := by
  have hs : Summable (fun p : ℕ => ‖factor k p - 1‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (f := fun p : ℕ => (((k:ℝ)^2+1) * 2^k) * (1 / (p:ℝ)^2)) ?_
      ((summable_one_div_nat_pow.mpr one_lt_two).mul_left _)
    intro p
    unfold factor
    split_ifs with h h'
    · have hp : 2 ≤ (p:ℝ) := by exact_mod_cast h.two_le
      have hp0 : 0 < (p:ℝ) := by linarith
      have hh : 1 / (p:ℝ) ≤ 1/2 := by gcongr
      have hd : 0 < 1 - 1/(p:ℝ) := by linarith
      have hu : (1/(2:ℝ))^k ≤ (1 - 1/(p:ℝ))^k := by gcongr; linarith
      obtain ⟨lo,hi⟩ := quad_error k (show 0 ≤ 1/(p:ℝ) by positivity) (by linarith)
      rw [Real.norm_eq_abs, div_sub_one (pow_pos hd k).ne', abs_div,abs_of_pos (pow_pos hd k)]
      apply (div_le_iff₀ (pow_pos hd k)).mpr
      apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity))
      rw [div_pow,one_pow]
      have he : (((k:ℝ)^2+1)*2^k)*(1/(p:ℝ)^2)*(1/2^k) =
          ((k:ℝ)^2+1)*(1/(p:ℝ))^2 := by field_simp
      rw [he,div_eq_mul_one_div (k:ℝ)]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (1/(p:ℝ))],by nlinarith [sq_nonneg (1/(p:ℝ))]⟩
    · have hp : 2 ≤ (p:ℝ) := by exact_mod_cast h.two_le
      have hp0 : 0 < (p:ℝ) := by linarith
      have hk : (p:ℝ) ≤ k := by exact_mod_cast le_of_not_gt h'
      have hh : 1 / (p:ℝ) ≤ 1/2 := by gcongr
      have hd : 0 < 1 - 1/(p:ℝ) := by linarith
      have hu : (1/(2:ℝ))^k ≤ (1 - 1/(p:ℝ))^k := by gcongr; linarith
      have hv : (1 - 1/(p:ℝ))^k ≤ 1 := pow_le_one₀ hd.le (by simp)
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ((one_le_div (pow_pos hd k)).mpr hv))]
      calc
        _ ≤ 1 / (1/(2:ℝ))^k := by
          exact (sub_le_self _ zero_le_one).trans (by gcongr)
        _ ≤ _ := by
          rw [div_pow,one_pow,one_div,one_div,inv_inv]
          field_simp
          nlinarith
    · simp; positivity
  simpa using Real.summable_log_one_add_of_summable hs.of_norm

lemma Vk_limit (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun n : ℕ => Vk k n * log n ^ k) atTop (𝓝 (C^k)) := by
  have hp : 0 < ∏' p, factor k p := by
    rw [← Real.rexp_tsum_eq_tprod (factor_pos k) (factor_sum k)]
    exact exp_pos _
  have hl := Lpos
  refine ⟨((∏' p, factor k p) * L^k)^((k:ℝ)⁻¹), by positivity, ?_⟩
  rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne']
  have hprod := (Real.multipliable_of_summable_log (factor_pos k) (factor_sum k)).hasProd.tendsto_prod_nat.comp
    (tendsto_add_atTop_nat 1)
  apply (hprod.mul (P_lim.pow k)).congr'
  filter_upwards with n
  simp only [Function.comp_apply, mul_pow, ← mul_assoc]
  congr 1
  unfold P Vk
  rw [prod_filter,← prod_pow]
  have he : ∏ q ∈ range (n+1), factor k q = ∏ q ∈ primes n, factor k q := by
    symm
    apply prod_subset
    · intro q hq
      exact mem_range.mpr (Nat.lt_succ_of_le ((primes_nat n q).mp hq).1)
    · intro q hq h
      exact ite_eq_right (fun h' => h ((primes_nat n q).mpr
        ⟨Nat.le_of_lt_succ (mem_range.mp hq),h'⟩))
  rw [he,← prod_mul_distrib]
  apply prod_congr rfl
  intro q hq
  have h := (mem_filter.mp hq).2
  have hpos := sub_pos.mpr ((div_lt_one (show (0:ℝ) < q by exact_mod_cast h.pos)).mpr
    (show (1:ℝ) < q by exact_mod_cast h.one_lt))
  rw [factor,ite_eq_left h, div_mul_cancel₀ _ (pow_pos hpos k).ne']

end
end Astra
namespace Astra
lemma shifted {f : ℝ → ℝ} {k : ℕ} {D : ℝ}
    (h : Tendsto (fun n : ℕ => f n * log n ^ k) atTop (𝓝 D)) :
    Tendsto (fun n : ℕ => f n * log ((n:ℝ)+1)^k) atTop (𝓝 D) := by
  have ht := h.mul (((log_shift 1 zero_le_one).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).pow k)
  rw [one_pow, mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  simp only [Function.comp_apply]
  rw [div_pow]
  field_simp

lemma real_limit {f : ℝ → ℝ} {k : ℕ} {D : ℝ} (hf : ∀ z : ℝ, f z = f ⌊z⌋₊)
    (hp : ∀ z, 0 < f z)
    (h : Tendsto (fun n : ℕ => f n * log n ^ k) atTop (𝓝 D)) :
    Tendsto (fun z : ℝ => f z * log z ^ k) atTop (𝓝 D) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.comp tendsto_nat_floor_atTop)
    ((shifted h).comp tendsto_nat_floor_atTop)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with z hz
    have hn : (1:ℝ) ≤ ⌊z⌋₊ := by exact_mod_cast (Nat.le_floor hz : 1 ≤ ⌊z⌋₊)
    simp only [Function.comp_apply]
    rw [hf z]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg hn)
      (log_le_log (by linarith) (Nat.floor_le (by linarith))) k) (hp _).le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with z hz
    simp only [Function.comp_apply]
    rw [hf z]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg hz)
      (log_le_log (by linarith) (Nat.lt_floor_add_one z).le) k) (hp _).le

lemma bernoulli_ratio {k : ℕ} (hk : 2 ≤ k) :
    (1 / (1 - 1 / (3.95 * (k:ℝ)))) ^ (4*k) < 3 := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  let t := 1 / (3.95 * (k:ℝ))
  have ht : t < 1 := (div_lt_one (by positivity : 0 < 3.95 * (k:ℝ))).mpr (by linarith)
  have he := one_add_mul_self_le_rpow_one_add (show (-1:ℝ) ≤ -t by linarith)
    (show (1:ℝ) ≤ k/2 by linarith)
  have ha : 6.9/7.9 ≤ (1-t)^((k:ℝ)/2) := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ he
    unfold t
    field_simp
    norm_num
  have hd : 0 < 1-t := by linarith
  have hb : 1 / (1-t)^((k:ℝ)/2) ≤ 7.9/6.9 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  calc
    _ = (1 / (1-t)^((k:ℝ)/2))^8 := by
      rw [div_pow, div_pow,one_pow,one_pow,← Real.rpow_mul_natCast hd.le,
        show (k:ℝ)/2 * ↑(8:ℕ) = ↑(4*k:ℕ) by push_cast; ring, Real.rpow_natCast]
    _ ≤ (7.9 / 6.9 : ℝ)^8 := by gcongr
    _ < 3 := by norm_num
end Astra
