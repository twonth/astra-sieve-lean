import Astra.Sieve
import PrimeNumberTheoremAnd.IEANTN.Mertens
open Filter Real Finset Topology Asymptotics
namespace Astra
noncomputable section

def P (n : ℕ) := ∏ q ∈ primes n, (1 - 1 / (q : ℝ))

def L := exp (-eulerMascheroniConstant)
lemma Lpos : 0 < L := exp_pos _

lemma P_lim : Tendsto (fun n : ℕ => P n * log n) atTop (𝓝 L) := by
  have ht := Mertens.E₃.bound''.mul
    (Asymptotics.IsEquivalent.refl (u := fun x : ℝ => log x) (l := atTop))
  have hc : Tendsto (fun x : ℝ => exp (-eulerMascheroniConstant) / log x * log x)
      atTop (𝓝 L) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact (div_mul_cancel₀ _ (log_pos hx).ne').symm
  have hm := (ht.symm.tendsto_nhds hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hm.congr'
  filter_upwards with n
  have he : (Ioc 0 ⌊(n:ℝ)⌋₊).filter Nat.Prime = primes n := by
    ext q
    rw [mem_filter, mem_Ioc,Nat.floor_natCast, primes_nat]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩
  simp only [Function.comp_apply,Pi.mul_apply,he,P]

def correction (q : ℕ) : ℝ :=
  if q.Prime ∧ 2 < q then 1 - 1 / ((q:ℝ)-1)^2 else 1

lemma corr_pos (q : ℕ) : 0 < correction q := by
  unfold correction
  split_ifs with h
  · have ht : (2:ℝ) < q := by exact_mod_cast h.2
    have hu : 1 < ((q:ℝ)-1)^2 := by nlinarith
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hu)
  · norm_num

lemma corr_sum : Summable (fun q => log (correction q)) := by
  have h : Summable (fun q : ℕ => ‖correction q - 1‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (f := fun q : ℕ => 4 * (1 / (q:ℝ)^2)) ?_
      ((summable_one_div_nat_pow.mpr one_lt_two).mul_left 4)
    intro q
    unfold correction
    split_ifs with h
    · have ht : (2:ℝ) < q := by exact_mod_cast h.2
      rw [sub_right_comm,sub_self,zero_sub,norm_neg,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      have hu : 0 < (q:ℝ)-1 := by linarith
      field_simp
      nlinarith
    · simp
  simpa using Real.summable_log_one_add_of_summable h.of_norm

lemma Cpos : 0 < ∏' q, correction q := by
  rw [← Real.rexp_tsum_eq_tprod corr_pos corr_sum]
  exact exp_pos _

lemma corr_limit : Tendsto (fun n : ℕ => ∏ q ∈ range (n+1), correction q)
    atTop (𝓝 (∏' q, correction q)) :=
  (Real.multipliable_of_summable_log corr_pos corr_sum).hasProd.tendsto_prod_nat.comp
    (tendsto_add_atTop_nat 1)


lemma c_pos : 0 < c := mul_pos (mul_pos (by norm_num) Lpos) (sqrt_pos.mpr Cpos)

lemma twin_prod (n : ℕ) (hn : 2 ≤ n) :
    V n = (2 * P n)^2 * ∏ q ∈ range (n+1), correction q := by
  have hm := (primes_nat n 2).mpr ⟨hn,Nat.prime_two⟩
  let T := (primes n).erase 2
  have he : ∏ q ∈ range (n+1), correction q = ∏ q ∈ T, correction q := by
    symm
    apply prod_subset
    · intro q hq
      exact mem_range.mpr (Nat.lt_succ_of_le ((primes_nat n q).mp (mem_erase.mp hq).2).1)
    · intro q hq ht
      apply ite_eq_right
      intro h
      exact ht (mem_erase.mpr ⟨h.2.ne', (primes_nat n q).mpr
        ⟨Nat.le_of_lt_succ (mem_range.mp hq),h.1⟩⟩)
  have hp : 2 * P n = ∏ q ∈ T, (1 - 1 / (q:ℝ)) := by
    unfold P T
    rw [← mul_prod_erase _ _ hm, ← mul_assoc]
    norm_num
  rw [he,hp,← prod_pow,← prod_mul_distrib]
  apply prod_congr rfl
  intro q hq
  have h := odd_gt hq
  have hh : (2:ℝ) < q := by exact_mod_cast h
  have h1 : 0 < (q:ℝ)-1 := by linarith
  have h2 : 0 < (q:ℝ) := by linarith
  rw [correction,ite_eq_left ⟨(mem_filter.mp (mem_erase.mp hq).2).2,h⟩]
  field_simp
  ring

lemma Vlim : Tendsto (fun n : ℕ => V n * log n ^2) atTop (𝓝 (c^2)) := by
  have he : c^2 = (2*L)^2 * ∏' q, correction q := by
    change (2*L*√(∏' q, correction q))^2 = _
    rw [mul_pow,sq_sqrt Cpos.le]
  rw [he]
  apply (((P_lim.const_mul 2).pow 2).mul corr_limit).congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [twin_prod n hn]
  ring

lemma log_shift (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun x : ℝ => log (x+a) / log x) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := a)).div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have hu := ((ht.const_add 1).log (by norm_num)).div_atTop tendsto_log_atTop
  have hh := hu.add_const 1
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx' : 0 < x := by linarith
  have hl := log_pos hx
  simp only [id_eq]
  rw [show 1 + a/x = (x+a)/x by rw [add_div,div_self hx'.ne'],
    log_div (by positivity) hx'.ne', sub_div, div_self hl.ne', sub_add_cancel]

end
end Astra
open Filter Real Finset Topology
namespace Astra
noncomputable section

lemma Vk_two (z : ℝ) : Vk 2 z = V z := by
  have he : (primes z).filter (2 < ·) = (primes z).erase 2 := by
    ext q
    rw [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.2.ne',h.1⟩,fun h => ⟨h.2,odd_gt (mem_erase.mpr h)⟩⟩
  unfold Vk V
  rw [he]
  norm_num

lemma Vnext : Tendsto (fun n : ℕ => V n * log ((n:ℝ)+1)^2) atTop (𝓝 (c^2)) := by
  have ht := Vlim.mul (((log_shift 1 zero_le_one).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2)
  rw [one_pow, mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  simp only [Function.comp_apply]
  field_simp

theorem sharper :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ x : ℝ, H < x →
      TwoResidueBound x ((7.9 * c / log (x / H))^2) := by
  have hc := c_pos
  have he : c^2 < (7.9 * c)^2 * (1/7.89)^2 := by
    nlinarith [pow_pos hc 2]
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Vnext.eventually (gt_mem_nhds he))
  obtain ⟨H,hH,h⟩ := uniform_estimate (k := 2) (by decide)
    (A := (7.9*c)^2) (t := 1/7.89) (by positivity) (by norm_num) (by norm_num)
    (by norm_num) (max N 2) (le_max_right ..) (by
      intro n hn
      rw [Vk_two]
      exact (hN n ((le_max_left _ _).trans hn)).le)
  refine ⟨H,hH,?_⟩
  intro x hx a z l R _ hR
  have hr := h z a x l R hx hR
  rw [Vk_two,B] at hr
  rw [div_pow (7.9*c)]
  exact hr

end
end Astra
