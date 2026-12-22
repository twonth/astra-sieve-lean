import Astra.Applications
open Filter Real Finset Topology
namespace Astra

theorem almostPrimeTwins :
    ∃ C X : ℝ, 0 < C ∧ ∀ x : ℝ, X < x →
      C * x / (log x)^2 ≤ pairs seven x := by
  obtain ⟨H,hH,hsharp⟩ := sharper
  have hH0 : 0 < H := by linarith
  have hc := c_pos
  have hv := real_limit (f := V) (fun z => by simp [V,primes]) V_pos Vlim
  let e : ℝ := 1/8
  have he : 0 < e := by unfold e; norm_num
  have ht := (ratio_limit (A := 7.9*c) hH0 (a := 2) (by norm_num) he hc hv).pow 4
  have eq : 7.9*c*e/c = 7.9/8 := by unfold e; field_simp
  rw [eq] at ht
  have hu : ((7.9/8:ℝ)^2)^4 < 1 := by norm_num
  obtain ⟨δ,hδ,hδ'⟩ := exists_between hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  have hzlim : Tendsto (fun x : ℝ => (x+2)^e) atTop atTop :=
    (tendsto_rpow_atTop he).comp (show Tendsto (fun x : ℝ => x+2) atTop atTop from
      tendsto_atTop_mono (fun x => show id x ≤ x+2 by simp) tendsto_id)
  have hcp : c^2/2 < c^2 := by nlinarith [pow_pos hc 2]
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((hv.comp hzlim).eventually (lt_mem_nhds hcp))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hzlim.eventually (eventually_ge_atTop 2))
  have hδp : 0 < 1-δ := by linarith
  refine ⟨(1-δ)*(c^2/2)/2, max (max H N) (max M (max K 2)), by positivity,?_⟩
  intro x hx
  simp only [max_lt_iff] at hx
  obtain ⟨⟨hh,hn⟩,hm,hk,hx⟩ := hx
  have hx0 : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  let z := (x+2)^e
  have hz : 2 ≤ z := hK x hk.le
  have heq : z^8 = x+2 := by
    unfold z e
    rw [one_div,show (8:ℝ) = ↑(8:ℕ) by norm_num]
    exact rpow_inv_natCast_pow (by positivity) (by decide)
  have hvz := V_pos z
  have hzx : z ≤ x := by
    by_contra! h
    have ht' := pow_lt_pow_left₀ h hx0.le (show 8 ≠ 0 by decide)
    have hh' : x^2 ≤ x^8 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith
  have hlow : c^2/2 ≤ V z * log x ^ 2 := by
    apply (show c^2/2 < V z * log z ^2 from hM x hm.le).le.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg (by linarith))
      (log_le_log (by linarith) hzx) 2) hvz.le
  have hs := hsharp x hh 0 z true twins hz (twins_ok z)
  rw [twins_W z hz,div_pow (7.9*c)] at hs
  have hc' := (comparable (by positivity) hs (show
    (((7.9*c)^2/log (x/H)^2)/V z)^4 ≤ δ from (hN x hn.le).le)).1
  refine le_trans ?_ (hc'.trans (rough_pairs hz heq))
  apply (div_le_iff₀ (by positivity)).mpr
  convert mul_le_mul_of_nonneg_left hlow (show 0 ≤ (1-δ)*x/2 by positivity) using 1 <;> ring
end Astra
