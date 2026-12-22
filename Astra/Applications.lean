import Astra.Uniform
namespace Astra
open Filter Real Finset Topology

lemma comparable {S M r δ : ℝ} (hM : 0 ≤ M) (h : |S - M| ≤ M * r)
    (hr : r ≤ δ) : (1 - δ) * M ≤ S ∧ S ≤ (1 + δ) * M := by
  obtain ⟨hl,hu⟩ := abs_le.mp (h.trans (mul_le_mul_of_nonneg_left hr hM))
  constructor <;> linarith

theorem kResidue_explicit (k : ℕ) (hk : 2 ≤ k) :
    ∃ X A D : ℝ, 0 < X ∧ 0 < A ∧ 0 < D ∧
      ∀ (a x : ℝ) (l : Bool) (R : Classes), X < x →
        let z := x ^ (1/(4*(k:ℝ)))
        Admissible k z R →
          A * x * W z R ≤ S a x z l R ∧ S a x z l R ≤ D * x * W z R := by
  have hk0 : 0 < k := by omega
  obtain ⟨C,H,hC,hH,hl,hm⟩ := main_k hk
  have hH0 : 0 < H := by linarith
  let e := 1 / (4*(k:ℝ))
  have he : 0 < e := by unfold e; positivity
  have ht := (ratio_limit (A := 3.95*k*C) hH0 (a := 0) le_rfl he hC hl).pow 4
  have eq : 3.95*k*C*e/C = 3.95/4 := by unfold e; field_simp
  rw [eq] at ht
  have hu : ((3.95/4:ℝ)^k)^4 < 1 := pow_lt_one₀ (by positivity)
    (pow_lt_one₀ (by norm_num) (by norm_num) hk0.ne') (by decide)
  obtain ⟨δ,hδ,hδ'⟩ := exists_between hu
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  refine ⟨max N H,1-δ,1+δ,hH0.trans_le (le_max_right ..),by linarith,by positivity,?_⟩
  intro a x l R hx z hR
  obtain ⟨hn,hh⟩ := max_lt_iff.mp hx
  have h := hN x hn.le
  simp only [add_zero] at h
  rw [mul_assoc,mul_assoc (1+δ)]
  exact comparable (mul_nonneg (hH0.trans hh).le (W_nonneg hR))
    (hm z a x l R hh hR) h.le

theorem kResidue (k : ℕ) (hk : 0 < k) :
    ∃ ε X A B : ℝ, 0 < ε ∧ 0 < X ∧ 0 < A ∧ 0 < B ∧
      ∀ (a x : ℝ) (l : Bool) (R : Classes), X < x →
        let z := x ^ ε
        Admissible k z R →
          A * x * W z R ≤ S a x z l R ∧ S a x z l R ≤ B * x * W z R := by
  let m := max 2 k
  have hm : 2 ≤ m := le_max_left ..
  have hm' : 0 < m := hk.trans_le (le_max_right ..)
  obtain ⟨X,A,D,hX,hA,hD,h⟩ := kResidue_explicit m hm
  refine ⟨1/(4*(m:ℝ)),X,A,D,by positivity,hX,hA,hD,?_⟩
  intro a x l R hx z hR
  exact h a x l R hx fun p hp =>
    ⟨(hR p hp).1,(hR p hp).2.trans (le_max_right ..)⟩

lemma rough_pairs {x z : ℝ} (hz : 2 ≤ z) (he : z^8 = x+2) :
    S 0 x z true twins ≤ pairs seven x := by
  classical
  let T := survivors 0 x z true twins
  have hs : T.image Int.toNat ⊆ (Icc 1 ⌊x⌋₊).filter (fun n => seven n ∧ seven (n+2)) := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hi,hp⟩ := mem_survivors.mp hn
    simp only [interval,ite_true,mem_Ioc,Int.floor_lt,Int.le_floor,zero_add] at hi
    have hn0 : 0 < n := by exact_mod_cast hi.1
    have hx : (n.toNat:ℝ) ≤ x := by rw [← Int.cast_natCast,Int.toNat_of_nonneg hn0.le]; exact hi.2
    have hd (q : ℕ) (hq : q.Prime) (hu : (q:ℝ) ≤ z) :
        ¬ q ∣ n.toNat ∧ ¬ q ∣ n.toNat+2 := by
      rw [← survives_iff _ _ hq.two_le,Int.toNat_of_nonneg hn0.le]
      exact hp q (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hu)),hq⟩)
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega,Nat.le_floor hx⟩,?_,?_⟩
    · exact seven_of_rough (by linarith : 1 ≤ z) (by omega) (by linarith)
        fun p hp' hdiv => lt_of_not_ge fun h => (hd p hp' h).1 hdiv
    · apply seven_of_rough (by linarith : 1 ≤ z) (by omega) (by push_cast; linarith)
      exact fun p hp' hdiv => lt_of_not_ge fun h => (hd p hp' h).2 hdiv
  have inj : Set.InjOn Int.toNat T := by
    have pos (n) (hn : n ∈ T) : 0 < n := by
      have hi := (mem_survivors.mp hn).1
      simp [interval] at hi
      omega
    intro a ha b hb hab
    have := pos a ha
    have := pos b hb
    omega
  unfold pairs
  change (T.card : ℝ) ≤ _
  rw [← card_image_iff.mpr inj]
  exact_mod_cast card_le_card hs

end Astra
