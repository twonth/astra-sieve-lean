import Astra.Uniform
open Filter Finset Real Topology
namespace Astra

lemma lower_Vk {k : ℕ} {C : ℝ} (hc : 0 < C)
    (hl : Tendsto (fun z : ℝ => Vk k z * log z ^ k) atTop (𝓝 (C^k))) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℝ, 2 ≤ z → D ≤ Vk k z * log z ^ k := by
  have hp := pow_pos hc k
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually (lt_mem_nhds
    (show C^k/2 < C^k by linarith)))
  let M := ⌈N⌉₊
  have hm : N ≤ M := Nat.le_ceil _
  have hw := floorWeight_pos M
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨min (C^k/2) (floorWeight M * log 2 ^ k),by positivity,?_⟩
  intro z hz
  by_cases h : N ≤ z
  · exact (min_le_left ..).trans (hN z h).le
  have sub : (primes z).filter (k < ·) ⊆ primes M := by
    intro q hq
    obtain ⟨hq',_⟩ := mem_filter.mp hq
    obtain ⟨hr,hp'⟩ := mem_filter.mp hq'
    have hn := Nat.floor_mono ((not_le.mp h).le.trans hm)
    rw [Nat.floor_natCast] at hn
    exact (primes_nat M q).mpr ⟨(Nat.le_of_lt_succ (mem_range.mp hr)).trans hn,hp'⟩
  have hb : floorWeight M ≤ Vk k z := by
    unfold floorWeight Vk
    rw [← prod_sdiff sub]
    refine (mul_le_of_le_one_left (by positivity) ?_).trans ?_
    · apply prod_le_one₀ (by intros; positivity)
      intro p hp'
      have hh := (mem_filter.mp (mem_sdiff.mp hp').1).2
      exact (div_le_one (by exact_mod_cast hh.pos)).mpr (by exact_mod_cast hh.pos)
    · apply prod_le_prod₀ (by intros; positivity)
      intro p hp'
      have ht := (mem_filter.mp hp').2
      have hp0 : 0 < (p:ℝ) := by exact_mod_cast (Nat.zero_le k).trans_lt ht
      rw [le_sub_iff_add_le, ← add_div,div_le_iff₀ hp0, one_mul, add_comm]
      exact_mod_cast ht
  exact (min_le_right _ _).trans (mul_le_mul hb
    (pow_le_pow_left₀ hl2.le (log_le_log (by norm_num) hz) _) (by positivity) (Vk_pos _ _).le)

lemma large_bound {x z H D A : ℝ} {k : ℕ} (hH : 1 ≤ H) (hx : H^2 < x)
    (hz : 2 ≤ z) (hA : 0 < A) (hD : 0 < D) (hv : D ≤ Vk k z * log z ^ k) :
    (B k A H x / Vk k z)^4 ≤
      (A * 2^k / D)^4 / (log x / log z)^(4*k) := by
  have hH0 : 0 < H := by linarith
  have hxH : H < x := by nlinarith
  have hl := log_pos (show 1 < x by linarith)
  have hz' := log_pos (show 1 < z by linarith)
  have hh : log x / 2 ≤ log (x/H) := by
    have he := log_le_log (by positivity) hx.le
    rw [log_pow] at he
    rw [log_div (by linarith) hH0.ne']
    norm_num at he
    linarith
  have hp := Vk_pos k z
  have hd : D / log z ^ k ≤ Vk k z := (div_le_iff₀ (by positivity)).mpr hv
  have hhh : 0 < log (x/H) := by linarith
  unfold B
  calc
    _ ≤ (A / (log x/2)^k / (D / log z ^ k))^4 := by gcongr
    _ = _ := by
      rw [Nat.mul_comm 4 k, pow_mul, ← div_pow, div_pow (log x) 2,div_pow (log x) (log z)]
      congr 1
      field_simp

lemma small_bound {k N : ℕ} {x z a : ℝ} {l : Bool} {R : Classes}
    (hz : 2 ≤ z) (hzx : z ≤ x) (hN : x ≤ N) (hR : Admissible k z R) :
    |S a x z l R - x * W z R| ≤ x * W z R *
      ((2 / floorWeight N * (log N / log 2)^(4*k)) / (log x / log z)^(4*k)) := by
  have hx : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  have hz' := log_pos (show 1 < z by linarith)
  have hl2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have hw := floorWeight_pos N
  rcases weight_or_empty (hzx.trans hN) hR a x l with h|⟨hs,hw'⟩
  · have hW := hw.trans_le h
    have hu : log x / log z ≤ log N / log 2 :=
      by
        have hh := log_le_log hx hN
        have hu := log_le_log (by norm_num : (0:ℝ) < 2) hz
        gcongr
    have hr : 2 / floorWeight N ≤
        2 / floorWeight N * (log N / log 2)^(4*k) / (log x / log z)^(4*k) := by
      apply (le_div_iff₀ (by positivity)).mpr
      gcongr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity))
    have hs : S a x z l R ≤ x+1 := by
      have hc := (abs_le.mp (interval_error a x l hx.le)).2
      unfold S
      exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (by linarith)
    have hs0 : 0 ≤ S a x z l R := by unfold S; positivity
    have hW1 : floorWeight N ≤ 1 := by
      apply prod_le_one₀ (by intros; positivity)
      intro q hq
      have hp := (mem_filter.mp hq).2
      exact (div_le_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.pos)
    have he : 1 ≤ 2 / floorWeight N := (one_le_div hw).mpr (by linarith)
    have hb : 2*x ≤ x * W z R * (2 / floorWeight N) := by
      rw [← mul_div_assoc,le_div_iff₀ hw]
      nlinarith [mul_le_mul_of_nonneg_left h hx.le]
    have hm := le_mul_of_one_le_right (show 0 ≤ x*W z R by positivity) he
    exact abs_le.mpr ⟨by linarith,by nlinarith [mul_pos hx hW]⟩
  · rw [hs,hw'];simp

end Astra
namespace Astra
theorem fundamentalLemma (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a x z : ℝ) (l : Bool) (R : Classes),
      2 ≤ z → z ≤ x → Admissible k z R →
        |S a x z l R - x * W z R| ≤
          x * W z R * (C / (log x / log z)^(4*k)) := by
  let m := max 2 k
  have hm : 2 ≤ m := le_max_left ..
  have hm0 : 0 < m := hk.trans_le (le_max_right ..)
  obtain ⟨C,H,hC,hH,hlim,hmain⟩ := main_k hm
  obtain ⟨D,hD,hV⟩ := lower_Vk hC hlim
  let N := ⌈H^2⌉₊
  let A := (3.95*m*C)^m
  have hA : 0 < A := by unfold A; positivity
  let C₁ := (A*2^m/D)^4
  let C₂ := 2 / floorWeight N * (log N / log 2)^(4*m)
  have h1 : 0 < C₁ := by unfold C₁; positivity
  have hmax := h1.trans_le (le_max_left C₁ C₂)
  refine ⟨max C₁ C₂,hmax,?_⟩
  intro a x z l R hz hzx hR
  have hx : 0 < x := by linarith
  have hM := mul_nonneg hx.le (W_nonneg hR)
  have hl := log_pos (show 1 < z by linarith)
  have hu : 1 ≤ log x / log z := (one_le_div hl).mpr (log_le_log (by linarith) hzx)
  have had : Admissible m z R := fun q hq => ⟨(hR q hq).1,(hR q hq).2.trans (le_max_right ..)⟩
  have hu' : 0 < log x / log z := by linarith
  refine le_trans (b := x * W z R * (max C₁ C₂ / (log x / log z)^(4*m))) ?_
    (mul_le_mul_of_nonneg_left (by
      exact div_le_div_of_nonneg_left hmax.le (by positivity)
        (pow_le_pow_right₀ hu (Nat.mul_le_mul_left _ (le_max_right ..)))) hM)
  by_cases hh : H^2 < x
  · have hhx : H < x := by nlinarith
    refine (hmain z a x l R hhx had).trans (mul_le_mul_of_nonneg_left ?_ hM)
    exact (large_bound hH hh hz hA hD (hV z hz)).trans
      (div_le_div_of_nonneg_right (le_max_left ..) (by positivity))
  · have hn : x ≤ (N:ℝ) := (le_of_not_gt hh).trans (Nat.le_ceil _)
    exact (small_bound hz hzx hn had).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_max_right ..) (by positivity)) hM)
end Astra
