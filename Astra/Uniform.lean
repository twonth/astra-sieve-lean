import Astra.Product
open Filter Real Finset Topology
namespace Astra
noncomputable section

lemma Vk_floor (k : ℕ) (z : ℝ) : Vk k z = Vk k ⌊z⌋₊ := by simp [Vk,primes]

lemma main_k {k : ℕ} (hk : 2 ≤ k) :
    ∃ C H : ℝ, 0 < C ∧ 1 ≤ H ∧
      Tendsto (fun z : ℝ => Vk k z * log z ^ k) atTop (𝓝 (C^k)) ∧
      ∀ z : ℝ, Estimate k H (B k ((3.95*k*C)^k) H) z (Vk k z) := by
  have hk0 : 0 < k := by omega
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨C,hC,hlim⟩ := Vk_limit k hk0
  let s := 1 / (3.95 * (k:ℝ))
  have hs : s < 1 := (div_lt_one (by positivity : 0 < 3.95*(k:ℝ))).mpr (by linarith)
  have hs0 : 0 < s := by unfold s; positivity
  have hc : ContinuousAt (fun t : ℝ => (1/(1-t))^(4*k)) s := by
    have : 1-s ≠ 0 := by linarith
    fun_prop
  have he : ∀ᶠ t in 𝓝[>] s, t < 1 ∧ (1/(1-t))^(4*k) < (3:ℝ) := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (gt_mem_nhds hs : ∀ᶠ t in 𝓝 s, t < 1).and
      (hc.eventually (gt_mem_nhds (bernoulli_ratio hk)))
  obtain ⟨t,ht,ht1,hpow⟩ := ((show ∀ᶠ t in 𝓝[>] s, s < t from self_mem_nhdsWithin).and he).exists
  change s < t at ht
  have h : C < (3.95*k*C)*t := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 3.95*(k:ℝ))).mp ht
    nlinarith [mul_lt_mul_of_pos_right h1 hC]
  have hh := pow_lt_pow_left₀ h hC.le hk0.ne'
  rw [mul_pow] at hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((shifted hlim).eventually (gt_mem_nhds hh))
  obtain ⟨H,hH,hmain⟩ := uniform_estimate hk0 (A := (3.95*k*C)^k)
    (by positivity) (hs0.trans ht) ht1 hpow.le (max N k) (le_max_right ..)
    (fun n hn => (hN n ((le_max_left _ _).trans hn)).le)
  exact ⟨C,H,hC,hH,real_limit (Vk_floor k) (Vk_pos k) hlim,hmain⟩

lemma log_adjust {H a : ℝ} (hH : 0 < H) (ha : 0 ≤ a) :
    Tendsto (fun x : ℝ => log (x+a) / log (x/H)) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := log H)).div_atTop tendsto_log_atTop
  have hu := (log_shift a ha).div (ht.const_sub 1) (by norm_num)
  rw [sub_zero,div_one] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  simp only [Pi.div_apply]
  rw [log_div hx0.ne' hH.ne', show 1-log H/log x = (log x-log H)/log x by
    rw [sub_div,div_self hl.ne'], div_div_div_cancel_right₀ hl.ne']

lemma ratio_limit {k : ℕ} {C A H a e : ℝ} {f : ℝ → ℝ}
    (hH : 0 < H) (ha : 0 ≤ a) (he : 0 < e) (hC : 0 < C)
    (h : Tendsto (fun z : ℝ => f z * log z ^ k) atTop (𝓝 (C^k))) :
    Tendsto (fun x : ℝ => B k (A^k) H x / f ((x+a)^e))
      atTop (𝓝 ((A*e/C)^k)) := by
  have hz : Tendsto (fun x : ℝ => (x+a)^e) atTop atTop :=
    (tendsto_rpow_atTop he).comp (show Tendsto (fun x : ℝ => x+a) atTop atTop from tendsto_atTop_mono (fun x => show id x ≤ x+a by simp [ha]) tendsto_id)
  have ht := (((log_adjust hH ha).const_mul (A*e)).pow k).div (h.comp hz) (by positivity)
  rw [mul_one,← div_pow] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx' : 1 < x+a := by linarith
  have hl : 0 < log (x+a) := log_pos hx'
  simp only [Pi.div_apply, Function.comp_apply, B,Real.log_rpow (by linarith : 0 < x+a)]
  rw [show A * e * (log (x+a)/log (x/H)) =
    A / log (x/H) * (e * log (x+a)) by ring, mul_pow,div_pow,mul_comm (f _),div_mul_eq_div_div,
    mul_div_cancel_right₀ _ (pow_pos (mul_pos he hl) k).ne']

end
end Astra
