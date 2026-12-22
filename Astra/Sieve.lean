import Astra.Definitions

section Step

namespace Astra
open Finset

/-- Growth of the error majorant. Here d = k/p and r = ν/p. -/
theorem growth {d r : ℝ} (hd : 0 ≤ d) (hlt : d < 1) (hr : r ≤ d) :
    1 + 3*d ≤ (1-r) / (1-d)^4 := by
  have h : 0 < 1-d := by linarith
  have h₁ : (1+d)*(1-d) ≤ 1 := by nlinarith [sq_nonneg d]
  have h₂ : 1 + 3*d ≤ (1+d)^3 := by
    nlinarith [sq_nonneg d, pow_nonneg hd 3]
  apply (le_div_iff₀ (pow_pos h 4)).2
  calc
    _ ≤ (1+d)^3 * (1-d)^4 := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = ((1+d)*(1-d))^3 * (1-d) := by ring
    _ ≤ (1:ℝ)^3 * (1-d) := by gcongr
    _ ≤ 1-r := by simpa using sub_le_sub_left hr (1:ℝ)

/-- The two cases of the induction. The local bound is needed only in Case 1.
M denotes xW, D the increase allowed in the error, and m the expected
number lost per residue class. -/
theorem sieveStep {ι : Type*} (s : Finset ι) (loss : ι → ℝ)
    {S M E D m : ℝ} (ih : |S - M| ≤ E)
    (hcount : 0 ≤ S - ∑ a ∈ s, loss a)
    (hmono : 0 ≤ ∑ a ∈ s, loss a)
    (hm : 0 ≤ m) (hD : 0 ≤ D)
    (hbudget : M ≤ E → s.card * m ≤ D)
    (localBound : E < M → ∃ e : ℝ, s.card * e ≤ D ∧
      ∀ a ∈ s, |loss a - m| ≤ e) :
    |(S - ∑ a ∈ s, loss a) - (M - s.card * m)| ≤ E + D := by
  obtain ⟨lo, hi⟩ := abs_le.mp ih
  by_cases h : E < M
  · obtain ⟨e, he, hl⟩ := localBound h
    have total := sum_le_sum (s := s) (fun a ha => hl a ha)
    have hh := (abs_sum_le_sum_abs (fun a => loss a - m) s).trans total
    rw [sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hh
    obtain ⟨hlow, hupp⟩ := abs_le.mp hh
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hM := le_of_not_gt h
    have h₁ := hbudget hM
    have h₂ : 0 ≤ (s.card : ℝ) * m := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem ratioEight {t : ℝ} (ht : t ≤ 1/8) :
    (1 / (1-t))^8 < 3 := by
  have h : 0 < 1-t := by linarith
  have h₁ : 1 / (1-t) ≤ 8/7 := (div_le_iff₀ h).2 (by linarith)
  calc
    _ ≤ (8/7 : ℝ)^8 := by gcongr
    _ < 3 := by norm_num

end Astra
end Step
section Applications

namespace Astra

private theorem largeProduct (z : ℝ) (hz : 1 ≤ z) (l : List ℕ)
    (h : ∀ p ∈ l, z < (p : ℝ)) (hne : l ≠ []) :
    z ^ l.length < (l.prod : ℝ) := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    have hp := h p (by simp)
    have hz' : 0 < z := by linarith
    have ht : z ^ l.length ≤ (l.prod : ℝ) := by
      by_cases e : l = []
      · simp [e]
      exact (ih (fun q hq => h q (by simp [hq])) e).le
    rw [List.length_cons, pow_succ', List.prod_cons, Nat.cast_mul]
    exact (mul_lt_mul_of_pos_right hp (pow_pos hz' _)).trans_le
      (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))

/-- Last step of Corollary 4, applied separately to n and n+2. -/
theorem seven_of_rough {z : ℝ} {n : ℕ} (hz : 1 ≤ z) (hn : 0 < n)
    (hsize : (n : ℝ) ≤ z^8)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → z < (p : ℝ)) : seven n := by
  unfold seven
  by_contra! h
  have hl : 8 ≤ n.primeFactorsList.length := by omega
  have he : n.primeFactorsList ≠ [] := by
    intro e
    simp [e] at hl
  have hprod := Nat.prod_primeFactorsList hn.ne'
  have hlt := largeProduct z hz n.primeFactorsList (fun p hp =>
    rough p (Nat.prime_of_mem_primeFactorsList hp) (hprod ▸ List.dvd_prod hp)) he
  rw [hprod] at hlt
  exact (not_lt_of_ge (hsize.trans (pow_le_pow_right₀ hz hl))) hlt

/-- At the last index with V ≥ b, the next factor is at least 1/3. -/
theorem brun_cutoff {s x v v' b : ℝ} (hx : 0 < x) (hb : 0 < b)
    (hv : b ≤ v) (hnext : v / 3 ≤ v') (hstop : v' < b)
    (hs : |s - x * (v / 2)| ≤ x * (v / 2) * (b / v)^4) :
    s < 3 * b * x := by
  have hv0 := hb.trans_le hv
  have h₁ : b / v ≤ 1 := (div_le_one hv0).2 hv
  have h₂ : (b / v)^4 ≤ 1 := pow_le_one₀ (by positivity) h₁
  have h₃ := (abs_le.mp hs).2.trans
    (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ x * (v / 2) by positivity))
  have h₄ : v < 3*b := by linarith
  nlinarith [mul_lt_mul_of_pos_right h₄ hx]

end Astra
end Applications
section Recurrence

namespace Astra
open Finset

/-- Counts removed by crossing off a single residue class. -/
def removed (T : Finset ℤ) (p a : ℕ) : ℝ :=
  ((T.filter fun n => (n % (p : ℤ)).toNat = a).card : ℝ)

def cross (T : Finset ℤ) (p : ℕ) (s : Finset ℕ) :=
  T.filter fun n => (n % (p : ℤ)).toNat ∉ s

theorem subtraction (T : Finset ℤ) (p : ℕ) (s : Finset ℕ) :
    ((cross T p s).card : ℝ) = T.card - ∑ a ∈ s, removed T p a := by
  induction s using Finset.induction_on with
  | empty => simp [cross]
  | @insert a s ha ih =>
    have split : cross T p (insert a s) =
        (cross T p s).filter fun n => ¬ (n % (p : ℤ)).toNat = a := by
      ext n
      simp [cross, and_comm, and_left_comm]
    have fiber : ((cross T p s).filter fun n => (n % (p : ℤ)).toNat = a) =
        T.filter fun n => (n % (p : ℤ)).toNat = a := by
      ext n
      simp only [cross, mem_filter]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, by rw [h.2]; exact ha⟩, h.2⟩
    have h := card_filter_add_card_filter_not (s := cross T p s)
      (fun n : ℤ => (n % (p : ℤ)).toNat = a)
    rw [fiber, ← split] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    rw [Nat.cast_add, ih] at h'
    rw [sum_insert ha]
    unfold removed at *
    linarith

/-- One prime step with the actual removal counts. The paper supplies
the last hypothesis by applying induction to the rescaled intervals. -/
theorem primeStep (T : Finset ℤ) (p : ℕ) (s : Finset ℕ)
    {M E d : ℝ} (hp : 0 < (p : ℝ)) (hM : 0 ≤ M)
    (hd : 0 ≤ d) (hlt : d < 1) (hr : (s.card : ℝ) / p ≤ d)
    (ih : |(T.card : ℝ) - M| ≤ E)
    (small : E < M → ∀ a ∈ s, |removed T p a - M / p| ≤ 3 * E / p) :
    |((cross T p s).card : ℝ) - M * (1 - (s.card : ℝ) / p)| ≤
      E * ((1 - (s.card : ℝ) / p) / (1-d)^4) := by
  have hE := (abs_nonneg _).trans ih
  have count : 0 ≤ (T.card : ℝ) - ∑ a ∈ s, removed T p a := by
    rw [← subtraction]
    positivity
  have mono : 0 ≤ ∑ a ∈ s, removed T p a :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have budget : M ≤ E → (s.card : ℝ) * (M / p) ≤ 3*d*E := by
    intro h
    calc
      _ = s.card / (p : ℝ) * M := by ring
      _ ≤ d * E := by gcongr
      _ ≤ 3*d*E := by nlinarith [mul_nonneg hd hE]
  have step := sieveStep s (removed T p) ih count mono (div_nonneg hM hp.le)
    (by positivity) budget (fun h => ⟨3 * E / p, by
      calc
        _ = s.card / (p : ℝ) * (3 * E) := by ring
        _ ≤ d * (3 * E) := by gcongr
        _ = _ := by ring, small h⟩)
  rw [subtraction, show M * (1 - (s.card : ℝ) / p) = M - s.card * (M / p) by ring]
  exact step.trans (by
    convert mul_le_mul_of_nonneg_left (growth hd hlt hr) hE using 1
    ring)

end Astra
end Recurrence
section Affine

noncomputable section
namespace Astra
open Finset

def survivors (a x z : ℝ) (l : Bool) (R : Classes) : Finset ℤ := by
  classical
  exact (interval a x l).filter fun n => ∀ q ∈ primes z, (n % (q : ℤ)).toNat ∉ R q

theorem mem_survivors {a x z : ℝ} {l : Bool} {R : Classes} {n : ℤ} :
    n ∈ survivors a x z l R ↔ n ∈ interval a x l ∧
      ∀ q ∈ primes z, (n % (q : ℤ)).toNat ∉ R q := by
  classical
  exact mem_filter

def pull (p r : ℕ) (R : Classes) : Classes := fun q =>
  (range q).filter fun t => (r + p*t) % q ∈ R q

theorem pull_card {p q : ℕ} (r : ℕ) (R : Classes)
    (hq : 0 < q) (hc : q.Coprime p) (hR : R q ⊆ range q) :
    (pull p r R q).card = (R q).card := by
  let f := fun t : ℕ => (r+p*t)%q
  have inj : Set.InjOn f (range q) := by
    intro a ha b hb he
    have h : r+p*a ≡ r+p*b [MOD q] := he
    exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl r) h)).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  have onto : (range q).image f = range q :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun _ _ =>
      mem_range.mpr (Nat.mod_lt _ hq)) (card_image_iff.mpr inj).ge
  apply card_bij (fun t _ => f t)
  · exact fun _ ht => (mem_filter.mp ht).2
  · exact fun _ ha _ hb => inj (mem_filter.mp ha).1 (mem_filter.mp hb).1
  · intro b hb
    have h := hR hb
    rw [← onto] at h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact ⟨t, mem_filter.mpr ⟨ht,hb⟩, rfl⟩

theorem pull_mem {p r q : ℕ} (R : Classes) (t : ℤ) (hq : 0 < q) :
    (t % (q : ℤ)).toNat ∈ pull p r R q ↔
    (((r : ℤ) + p*t) % (q : ℤ)).toNat ∈ R q := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hn := Int.emod_nonneg t hq'.ne'
  have ht := (Int.toNat_lt hn).mpr (Int.emod_lt_of_pos t hq')
  have h : ((↑(t % (q : ℤ)).toNat : ℤ)) ≡ t [ZMOD (q : ℤ)] := by
    rw [Int.toNat_of_nonneg hn]
    exact Int.emod_emod t q
  have e := (h.mul_left (p : ℤ)).add_left (r : ℤ)
  unfold Int.ModEq at e
  rw [pull, mem_filter, mem_range, and_iff_right ht, ← e]
  simp only [← Int.natCast_mul, ← Int.natCast_add, ← Int.natCast_emod, Int.toNat_natCast]

theorem affine_interval (a x : ℝ) (l : Bool) (r p : ℕ) (hp : 0 < p) (t : ℤ) :
    t ∈ interval ((a-r)/p) (x/p) l ↔ (r : ℤ) + p*t ∈ interval a x l := by
  have h : (0 : ℝ) < p := by positivity
  cases l <;> simp [interval, Int.ceil_le, Int.lt_ceil, Int.floor_lt, Int.le_floor,
    ← add_div, div_le_iff₀ h, lt_div_iff₀ h, div_lt_iff₀ h, le_div_iff₀ h] <;>
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem rescale (a x z : ℝ) (l : Bool) (R : Classes) {p r : ℕ}
    (hp : 0 < p) (hr : r < p) :
    removed (survivors a x z l R) p r =
      S ((a-r)/p) (x/p) z l (pull p r R) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have equiv (t : ℤ) :
      t ∈ survivors ((a-r)/p) (x/p) z l (pull p r R) ↔
      (r : ℤ) + p*t ∈ survivors a x z l R := by
    rw [mem_survivors, mem_survivors, affine_interval a x l r p hp]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro q
    apply forall_congr'
    intro hq
    exact not_congr (pull_mem R t (mem_filter.mp hq).2.pos)
  symm
  change ((survivors _ _ _ _ _).card : ℝ) = _
  unfold removed
  congr 1
  apply card_bij (fun t _ => (r : ℤ) + p*t)
  · intro t ht
    apply mem_filter.mpr
    refine ⟨(equiv t).mp ht, ?_⟩
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  · intro t _ u _ e
    exact mul_left_cancel₀ hp'.ne' (add_left_cancel e)
  · intro n hn
    obtain ⟨h,he⟩ := mem_filter.mp hn
    have hn' := Int.emod_nonneg n hp'.ne'
    have e : (r : ℤ) + p*(n / p) = n := by
      rw [← he, Int.toNat_of_nonneg hn', Int.emod_add_mul_ediv]
    exact ⟨n / p, (equiv _).mpr (e.symm ▸ h : (r : ℤ) + p*(n / p) ∈ survivors a x z l R), e⟩

end Astra
end
end Affine
section Induction

namespace Astra
open Finset Real
noncomputable section

theorem W_nonneg {k : ℕ} {R : Classes} {z : ℝ} (h : Admissible k z R) :
    0 ≤ W z R := by
  apply prod_nonneg
  intro q hq
  have hp : (0 : ℝ) < q := by exact_mod_cast (mem_filter.mp hq).2.pos
  apply sub_nonneg.mpr
  apply (div_le_one hp).mpr
  exact_mod_cast (card_le_card (h q hq).1).trans (card_range q).le

theorem pull_ok {k p : ℕ} {R : Classes} {z : ℝ} (r : ℕ)
    (hp : p.Prime) (hn : p ∉ primes z) (h : Admissible k z R) :
    Admissible k z (pull p r R) ∧ W z (pull p r R) = W z R := by
  have he (q) (hq : q ∈ primes z) : (pull p r R q).card = (R q).card := by
    have hq' := (mem_filter.mp hq).2
    exact pull_card r R hq'.pos ((Nat.coprime_primes hq' hp).mpr
      (by rintro rfl; contradiction)) (h q hq).1
  constructor
  · intro q hq
    exact ⟨filter_subset _ _, (he q hq).trans_le (h q hq).2⟩
  · apply prod_congr rfl
    intro q hq
    rw [he q hq]

def Estimate (k : ℕ) (H : ℝ) (b : ℝ → ℝ) (z v : ℝ) : Prop :=
  ∀ (a x : ℝ) (l : Bool) (R : Classes), H < x → Admissible k z R →
    |S a x z l R - x * W z R| ≤ x * W z R * (b x / v)^4

theorem advance {k p : ℕ} {z y v H : ℝ} {b : ℝ → ℝ}
    (hH : 0 ≤ H) (hv : 0 < v) (hp : p.Prime) (hk : k < p)
    (hn : p ∉ primes z) (hy : primes y = insert p (primes z))
    (ih : Estimate k H b z v)
    (ratio : ∀ x, H < x → b x < v →
      H < x / p ∧ (b (x / p))^4 ≤ 3 * (b x)^4) :
    Estimate k H b y (v * (1 - k / (p : ℝ))) := by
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
  refine (primeStep (survivors a x z l R) p (R p) hp' hM (by positivity)
    hd hcard (ih a x l R hx old) ?_).trans ?_
  · intro hsmall r hr
    have hb : b x < v := by
      by_contra! h
      have hu := one_le_pow₀ ((one_le_div hv).mpr h) (n := 4)
      exact (not_le.mpr hsmall) (le_mul_of_one_le_right hM hu)
    obtain ⟨hx',he⟩ := ratio x hx hb
    obtain ⟨had,hw⟩ := pull_ok r hp hn old
    rw [rescale a x z l R hp.pos (mem_range.mp (hnew.1 hr))]
    have hf := ih ((a-r)/p) (x/p) l (pull p r R) hx' had
    rw [hw, div_mul_eq_mul_div] at hf
    refine hf.trans ?_
    rw [div_pow, div_pow]
    calc
      _ ≤ x * W z R / p * ((3 * b x ^ 4) / v ^ 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (by positivity))
          (div_nonneg hM hp'.le)
      _ = _ := by ring
  · apply le_of_eq
    rw [div_mul_eq_div_div, div_pow (b x / v)]
    ring

end
end Astra
end Induction
section Euler

namespace Astra
open Finset Real
noncomputable section

def rough (n : ℕ) (s : Finset ℕ) :=
  (Icc 1 n).filter fun m => ∀ q ∈ s, ¬ q ∣ m

def mass (T : Finset ℕ) : ℝ := ∑ m ∈ T, (m : ℝ)⁻¹

lemma mass_mono {T U : Finset ℕ} (h : T ⊆ U) : mass T ≤ mass U :=
  sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

lemma remove_mass (n q : ℕ) (s : Finset ℕ) (hq : 0 < q) :
    (1 - (q : ℝ)⁻¹) * mass (rough n s) ≤ mass (rough n (insert q s)) := by
  let T := rough n s
  let D := T.filter (q ∣ ·)
  have hsub : D ⊆ T.image (q * ·) := by
    intro m hm
    obtain ⟨ht, ⟨k,rfl⟩⟩ := mem_filter.mp hm
    obtain ⟨hi,ha⟩ := mem_filter.mp ht
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    refine mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩,rfl⟩
    · by_contra! h
      simp [show k = 0 by omega] at hl
    · exact (Nat.le_mul_of_pos_left _ hq).trans hu
    · exact fun p hp hd => ha p hp (dvd_mul_of_dvd_right hd q)
  have hmass := mass_mono hsub
  unfold mass at hmass
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h)] at hmass
  simp only [Nat.cast_mul, mul_inv_rev, ← sum_mul] at hmass
  have eq : rough n (insert q s) = T.filter (fun m => ¬ q ∣ m) := by
    ext m
    simp [T,rough, and_assoc,and_comm,and_left_comm]
  have split := sum_filter_add_sum_filter_not T (q ∣ ·) (fun m => (m : ℝ)⁻¹)
  rw [eq]
  unfold mass
  change (1 - (q : ℝ)⁻¹) * (∑ m ∈ T, (m : ℝ)⁻¹) ≤ _
  unfold D at hmass
  linarith

lemma product_mass (n : ℕ) (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q) :
    (∏ q ∈ s, (1 - (q : ℝ)⁻¹)) * mass (Icc 1 n) ≤ mass (rough n s) := by
  induction s using Finset.induction_on with
  | empty => simp [rough]
  | @insert q s hq ih =>
    have hp := hs q (mem_insert_self ..)
    have h : 1 ≤ (q : ℝ) := by exact_mod_cast hp.pos
    rw [prod_insert hq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih fun p h => hs p (mem_insert_of_mem h))
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ h))).trans (remove_mass n q s hp.pos)

lemma log_mass (n : ℕ) : log ((n : ℝ)+1) ≤ mass (Icc 1 n) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have hp : 0 < (n : ℝ)+1 := by positivity
    have ht := log_le_sub_one_of_pos (show 0 < ((n : ℝ)+1+1)/(n+1) by positivity)
    rw [log_div (by positivity) hp.ne', add_div, div_self hp.ne', one_div] at ht
    have eq : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext m
      simp only [mem_insert,mem_Icc]
      omega
    unfold mass at *
    rw [eq, sum_insert (by simp), Nat.cast_succ]
    linarith

lemma primes_nat (n q : ℕ) : q ∈ primes (n : ℝ) ↔ q ≤ n ∧ q.Prime := by
  simp [primes]

lemma euler (n : ℕ) :
    (∏ q ∈ primes (n : ℝ), (1 - (q : ℝ)⁻¹)) * log ((n : ℝ)+1) ≤ 1 := by
  have hs (q) (hq : q ∈ primes (n : ℝ)) := ((primes_nat n q).mp hq).2
  have h : 0 ≤ ∏ q ∈ primes (n : ℝ), (1 - (q : ℝ)⁻¹) := by
    apply prod_nonneg
    intro q hq
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hs q hq).pos))
  refine (mul_le_mul_of_nonneg_left (log_mass n) h).trans
    ((product_mass n _ hs).trans ?_)
  have sub : rough n (primes (n : ℝ)) ⊆ {1} := by
    intro m hm
    obtain ⟨hi,ha⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    apply mem_singleton.mpr
    by_contra hne
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
    exact ha p ((primes_nat n p).mpr ⟨(Nat.le_of_dvd hl hd).trans hu,hp⟩) hd
  exact (mass_mono sub).trans (by simp [mass])

end
end Astra
end Euler
section Base

namespace Astra
open Finset Real
noncomputable section

lemma interval_error (a x : ℝ) (l : Bool) (hx : 0 ≤ x) :
    |((interval a x l).card : ℝ) - x| ≤ 1 := by
  have h : a ≤ a+x := by linarith
  cases l
  · simp only [interval, Bool.false_eq_true, ite_false]
    rw [← Int.cast_natCast, Int.card_Ico_of_le _ _ (Int.ceil_mono h), Int.cast_sub]
    exact abs_le.mpr ⟨by linarith [Int.le_ceil (a+x), Int.ceil_lt_add_one a],
      by linarith [Int.le_ceil a, Int.ceil_lt_add_one (a+x)]⟩
  · simp only [interval, ite_true]
    rw [← Int.cast_natCast, Int.card_Ioc_of_le _ _ (Int.floor_mono h), Int.cast_sub]
    exact abs_le.mpr ⟨by linarith [Int.floor_le a, Int.lt_floor_add_one (a+x)],
      by linarith [Int.floor_le (a+x), Int.lt_floor_add_one a]⟩

lemma same_primes {y z : ℝ} (h : primes y = primes z) (a x : ℝ) (l : Bool)
    (R : Classes) : S a x y l R = S a x z l R ∧ W y R = W z R ∧ V y = V z := by
  simp [S,W,V,h]

lemma prime_succ (n : ℕ) (hp : (n+1).Prime) :
    primes ↑(n+1 : ℕ) = insert (n+1) (primes n) := by
  ext q
  rw [mem_insert, primes_nat, primes_nat]
  by_cases e : q = n+1
  · simp [e,hp]
  · simp [e, show q ≤ n+1 ↔ q ≤ n by omega]

lemma composite_succ (n : ℕ) (hp : ¬ (n+1).Prime) :
    primes ↑(n+1 : ℕ) = primes n := by
  ext q
  rw [primes_nat, primes_nat]
  by_cases e : q = n+1
  · simp [e,hp]
  · rw [show q ≤ n+1 ↔ q ≤ n by omega]

def period (n : ℕ) : ℝ := ∏ p ∈ primes n, (p:ℝ)

lemma period_pos (n : ℕ) : 0 < period n :=
  prod_pos fun p hp => by exact_mod_cast (mem_filter.mp hp).2.pos

lemma period_mono {n N : ℕ} (hn : n ≤ N) : period n ≤ period N := by
  have sub : primes n ⊆ primes N := by
    intro q hq
    rw [primes_nat] at hq ⊢
    exact ⟨hq.1.trans hn,hq.2⟩
  unfold period
  rw [← prod_sdiff sub]
  apply le_mul_of_one_le_left (period_pos n).le
  exact one_le_prod₀ fun i hi => by exact_mod_cast (mem_filter.mp (mem_sdiff.mp hi).1).2.pos

/-- Constructive CRT count. Partition by the allowed residues at the last prime.
On each progression, the earlier coprime congruences pull back bijectively.
Each leaf is one class modulo the full period, with discrepancy at most one. -/
lemma finite_error (k n : ℕ) (a x : ℝ) (l : Bool) (R : Classes)
    (hx : 0 ≤ x) (hR : Admissible k n R) :
    |S a x n l R - x * W n R| ≤ period n * W n R := by
  induction n generalizing a x R with
  | zero =>
    have he : primes 0 = ∅ := by ext; simp [primes]; rintro rfl; decide
    simpa [S,W,period,he] using interval_error a x l hx
  | succ n ih =>
    by_cases hp : (n+1).Prime
    · have hy := prime_succ n hp
      have hn : n+1 ∉ primes (n:ℝ) := by simp [primes_nat]
      have old : Admissible k n R := fun q hq => hR q (by rw [hy]; exact mem_insert_of_mem hq)
      have new := hR (n+1) (by rw [hy]; exact mem_insert_self ..)
      have hS : S a x ↑(n+1:ℕ) l R =
          ((cross (survivors a x n l R) (n+1) (R (n+1))).card : ℝ) := by
        change ((survivors a x ↑(n+1:ℕ) l R).card : ℝ) = _
        congr 2
        ext m
        rw [cross, mem_filter, mem_survivors, mem_survivors, hy, forall_mem_insert]
        tauto
      have hW : W ↑(n+1:ℕ) R = W n R * (1 - (R (n+1)).card / (↑(n+1:ℕ):ℝ)) := by
        unfold W
        rw [hy, prod_insert hn, mul_comm]
      let E := period n * W n R
      let T := range (n+1) \ R (n+1)
      let m := x * W n R / (↑(n+1:ℕ):ℝ)
      let f := removed (survivors a x n l R) (n+1)
      have each (r) (hr : r ∈ T) : |f r - m| ≤ E := by
        obtain ⟨had,hw⟩ := pull_ok r hp hn old
        have hf := ih ((a-r)/↑(n+1:ℕ)) (x/↑(n+1:ℕ)) (pull (n+1) r R) (by positivity) had
        rw [hw, div_mul_eq_mul_div] at hf
        unfold f
        rw [rescale a x n l R hp.pos (mem_range.mp (mem_sdiff.mp hr).1)]
        exact hf
      have hs := (abs_sum_le_sum_abs (fun r => f r - m) T).trans (sum_le_sum each)
      rw [sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hs
      have hempty : cross (survivors a x n l R) (n+1) (range (n+1)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hpos : (0:ℤ) < ↑(n+1:ℕ) := by positivity
        exact (mem_filter.mp hu).2 (mem_range.mpr
          ((Int.toNat_lt (Int.emod_nonneg _ hpos.ne')).mpr (Int.emod_lt_of_pos _ hpos)))
      have total := subtraction (survivors a x n l R) (n+1) (range (n+1))
      rw [hempty,card_empty,Nat.cast_zero] at total
      have mulp : period ↑(n+1:ℕ) = ↑(n+1:ℕ) * period n := by
        unfold period
        rw [hy,prod_insert hn]
      have sumT : S a x ↑(n+1:ℕ) l R = ∑ r ∈ T, f r := by
        rw [hS,subtraction]
        exact sub_eq_iff_eq_add.mpr ((sub_eq_zero.mp total.symm).trans (sum_sdiff new.1).symm)
      have cardT : (T.card:ℝ) = (↑(n+1:ℕ):ℝ) - (R (n+1)).card := by
        rw [show T.card = _ from card_sdiff_of_subset new.1, Nat.cast_sub (card_le_card new.1),card_range]
      rw [sumT,hW,mulp]
      rw [cardT] at hs
      have hp0 : (0:ℝ) < ↑(n+1:ℕ) := by positivity
      convert hs using 1
      · unfold m; congr 2; field_simp
      · unfold E; field_simp
    · have he := composite_succ n hp
      obtain ⟨hs,hw,_⟩ := same_primes he a x l R
      unfold Admissible at hR
      rw [he] at hR
      unfold period
      rw [hs,hw,he]
      exact ih a x R hx hR

end
end Astra
end Base
section Ratio

namespace Astra
open Finset Real
noncomputable section

lemma odd_gt {z : ℝ} {q : ℕ} (hq : q ∈ (primes z).erase 2) : 2 < q := by
  obtain ⟨hne,hm⟩ := mem_erase.mp hq
  exact lt_of_le_of_ne (mem_filter.mp hm).2.two_le (Ne.symm hne)

lemma V_pos (z : ℝ) : 0 < V z := by
  apply prod_pos
  intro q hq
  have h : (2 : ℝ) < q := by exact_mod_cast odd_gt hq
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < q)).mpr h)

lemma euler_two (n : ℕ) (hn : 2 ≤ n) : V n * log ((n:ℝ)+1)^2 ≤ 4 := by
  let T := (primes (n:ℝ)).erase 2
  let P := ∏ q ∈ T, (1 - (q:ℝ)⁻¹)
  have hP : 0 ≤ P := by
    apply prod_nonneg
    intro q hq
    have ht : 2 < q := odd_gt hq
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ q by omega)))
  have hv : V n ≤ P^2 := by
    unfold P
    rw [← prod_pow]
    apply prod_le_prod₀
    · intro q hq
      have h : (2 : ℝ) < q := by exact_mod_cast odd_gt hq
      exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ) < q)).mpr h.le)
    · intro q _
      rw [div_eq_mul_inv]
      nlinarith [sq_nonneg (q:ℝ)⁻¹]
  have he := euler n
  rw [← mul_prod_erase _ _ ((primes_nat n 2).mpr ⟨hn,Nat.prime_two⟩)] at he
  norm_num at he
  have hu : P * log ((n:ℝ)+1) ≤ 2 := by
    unfold P T
    linarith
  have hl : 0 ≤ P * log ((n:ℝ)+1) :=
    mul_nonneg hP (log_nonneg (by simp))
  refine (mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans ?_
  rw [← mul_pow]
  nlinarith

def basicB (x : ℝ) := (16 / log x)^2

lemma basic_ratio (n : ℕ) (hn : 2 ≤ n) (x : ℝ) (hx : 1 < x)
    (hb : basicB x < V n) :
    1 < x / (↑(n+1 : ℕ) : ℝ) ∧
      (basicB (x / (↑(n+1 : ℕ) : ℝ)))^4 ≤ 3 * basicB x ^4 := by
  rw [Nat.cast_succ]
  have hx' := log_pos hx
  have hp : 0 < log ((n:ℝ)+1) := log_pos (by exact_mod_cast (show 1 < n+1 by omega))
  have h := (mul_lt_mul_of_pos_right hb (pow_pos hp 2)).trans_le (euler_two n hn)
  unfold basicB at h
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at h
  have key : 8 * log ((n:ℝ)+1) < log x := by nlinarith
  have hu : (n:ℝ)+1 < x :=
    (log_lt_log_iff (by positivity) (by linarith)).mp (by linarith)
  refine ⟨(one_lt_div (by positivity)).mpr hu, ?_⟩
  have hr := (ratioEight (t := log ((n:ℝ)+1) / log x)
    ((div_le_iff₀ hx').mpr (by linarith))).le
  have he : 16 / log (x / ((n:ℝ)+1)) =
      (16 / log x) * (1 / (1 - log ((n:ℝ)+1) / log x)) := by
    rw [log_div (by linarith) (by positivity),
      show 1 - log ((n:ℝ)+1) / log x = (log x - log ((n:ℝ)+1)) / log x by
        rw [sub_div, div_self hx'.ne']]
    have hsub : 0 < log x - log ((n:ℝ)+1) := by linarith
    field_simp
  unfold basicB
  rw [he, ← pow_mul, ← pow_mul, mul_pow, mul_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

end
end Astra
end Ratio
section Two

namespace Astra
open Finset Real

lemma blocked {q : ℕ} {z : ℝ} {R : Classes} (hq : q ∈ primes z)
    (h : R q = range q) (a x : ℝ) (l : Bool) :
    S a x z l R = 0 ∧ W z R = 0 := by
  have hp : (0:ℤ) < q := by exact_mod_cast (mem_filter.mp hq).2.pos
  have he : survivors a x z l R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    apply (mem_survivors.mp hn).2 q hq
    rw [h, mem_range]
    exact (Int.toNat_lt (Int.emod_nonneg _ hp.ne')).mpr (Int.emod_lt_of_pos _ hp)
  constructor
  · change ((survivors a x z l R).card : ℝ) = 0
    simp [he]
  · apply prod_eq_zero hq
    rw [h, card_range, div_self (by exact_mod_cast hp.ne'), sub_self]

lemma log_power (x : ℝ) (hx : 1 < x) : (log x)^8 ≤ 8^8 * x := by
  have h := add_one_le_exp (log x / 8)
  have ht : log x ≤ 8 * exp (log x / 8) := by linarith
  have he : exp (log x / 8)^8 = x := by
    rw [← exp_nat_mul]
    norm_num
    rw [show 8 * (log x / 8) = log x by ring, exp_log (by linarith)]
  exact (pow_le_pow_left₀ (log_pos hx).le ht 8).trans (by rw [mul_pow,he])

lemma primes_two : primes (↑(2:ℕ):ℝ) = {2} := by
  ext q
  rw [primes_nat, mem_singleton]
  exact ⟨fun h => le_antisymm h.1 h.2.two_le, by rintro rfl; exact ⟨le_rfl,Nat.prime_two⟩⟩

lemma base_two : Estimate 2 1 basicB (↑(2:ℕ):ℝ) (V (↑(2:ℕ):ℝ)) := by
  intro a x l R hx hR
  have hm : 2 ∈ primes (↑(2:ℕ):ℝ) := by rw [primes_two]; simp
  by_cases h : R 2 = range 2
  · obtain ⟨hs,hw⟩ := blocked hm h a x l
    rw [hs, hw]; simp
  have hc : (R 2).card < 2 := by
    apply lt_of_not_ge
    intro hge
    exact h (eq_of_subset_of_card_le (hR 2 hm).1 ((card_range 2).trans_le hge))
  have hw : 1/2 ≤ W (↑(2:ℕ):ℝ) R := by
    unfold W
    rw [primes_two,prod_singleton]
    have ht : ((R 2).card:ℝ) ≤ 1 := by exact_mod_cast (show (R 2).card ≤ 1 by omega)
    norm_num
    linarith
  have hv : V (↑(2:ℕ):ℝ) = 1 := by unfold V; rw [primes_two]; simp
  have hpar : |S a x ↑(2:ℕ) l R - x * W ↑(2:ℕ) R| ≤ 1 := by
    by_cases h0 : (R 2).card = 0
    · have he := card_eq_zero.mp h0
      unfold S W
      rw [primes_two]
      simpa [he] using interval_error a x l (by linarith)
    · refine (finite_error 2 2 a x l R (by linarith) hR).trans ?_
      unfold period W
      rw [primes_two,prod_singleton,prod_singleton, show (R 2).card = 1 by omega]
      norm_num
  refine hpar.trans ?_
  unfold basicB
  rw [hv, div_one, ← pow_mul, div_pow, ← mul_div_assoc]
  have hl := log_pos hx
  norm_num
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [log_power x hx, mul_le_mul_of_nonneg_left hw (show 0 ≤ x by linarith)]

lemma two_nat (n : ℕ) (hn : 2 ≤ n) : Estimate 2 1 basicB n (V n) := by
  induction n, hn using Nat.le_induction with
  | base => exact base_two
  | succ n hn ih =>
    by_cases hp : (n+1).Prime
    · have hy := prime_succ n hp
      have hv : V ↑(n+1:ℕ) = V n * (1 - (↑(2:ℕ):ℝ) / ↑(n+1:ℕ)) := by
        unfold V
        rw [hy, erase_insert_of_ne (by omega : n+1 ≠ 2), prod_insert, mul_comm]
        · norm_num
        · simp [primes_nat]
      rw [hv]
      exact advance zero_le_one (V_pos _) hp (by omega) (by simp [primes_nat]) hy ih
        (basic_ratio n hn)
    · have he := composite_succ n hp
      intro a x l R hx hR
      obtain ⟨hs,hw,hv⟩ := same_primes he a x l R
      unfold Admissible at hR
      rw [he] at hR
      rw [hs,hw,hv]
      exact ih a x l R hx hR

theorem twoResidue (x : ℝ) (hx : 1 < x) :
    TwoResidueBound x ((16 / log x)^2) := by
  intro a z l R hz hR
  have he : primes z = primes (⌊z⌋₊:ℝ) := by simp [primes]
  have hn : 2 ≤ ⌊z⌋₊ := Nat.le_floor (by norm_num; exact hz)
  obtain ⟨hs,hw,hv⟩ := same_primes he a x l R
  unfold Admissible at hR
  rw [he] at hR
  rw [hs,hw,hv]
  exact two_nat _ hn a x l R hx hR

end Astra
end Two
section Twins
namespace Astra
open Finset Real

def twins : Classes := fun q => {0, q-2}

lemma twins_ok (z : ℝ) : Admissible 2 z twins := by
  intro q hq
  have h := (mem_filter.mp hq).2.two_le
  constructor
  · intro r hr
    simp only [twins,mem_insert,mem_singleton] at hr
    exact mem_range.mpr (by omega)
  · exact (card_insert_le ..).trans (by simp)

lemma twins_W (z : ℝ) (hz : 2 ≤ z) : W z twins = V z / 2 := by
  have hm : 2 ∈ primes z := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by norm_num; exact hz))), Nat.prime_two⟩
  unfold W V
  rw [← mul_prod_erase _ _ hm]
  have eq : ∀ q ∈ (primes z).erase 2, (twins q).card = 2 := by
    intro q hq
    have ht := odd_gt hq
    simp [twins, show 0 ≠ q-2 by omega]
  have he : (∏ q ∈ (primes z).erase 2, (1 - ((twins q).card : ℝ) / q)) =
      ∏ q ∈ (primes z).erase 2, (1 - 2 / (q:ℝ)) := by
    apply prod_congr rfl
    intro q hq
    rw [eq q hq]; norm_num
  rw [he,show (twins 2).card = 1 by decide]
  norm_num
  ring

lemma survives_iff (n q : ℕ) (hq : 2 ≤ q) :
    ((n : ℤ) % (q : ℤ)).toNat ∉ twins q ↔ ¬ q ∣ n ∧ ¬ q ∣ n+2 := by
  simp only [← Int.natCast_emod,Int.toNat_natCast,twins,mem_insert,mem_singleton,not_or]
  have h : (n+2)%q = 0 ↔ n%q = q-2 ∨ (n%q = 0 ∧ q = 2) := by
    rw [← Nat.mod_add_mod]
    have ht := Nat.mod_lt n (show 0 < q by omega)
    by_cases hle : n%q + 2 < q
    · rw [Nat.mod_eq_of_lt hle]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,h]
  tauto

lemma count_twins (x : ℝ) (N : ℕ) :
    pairs Nat.Prime x ≤ N + S 0 x N true twins := by
  let T := (Icc 1 ⌊x⌋₊).filter fun n => Nat.Prime n ∧ Nat.Prime (n+2)
  let U := survivors 0 x N true twins
  have hsub : T.image (Nat.cast : ℕ → ℤ) ⊆ (Icc (1:ℤ) N) ∪ U := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hi,hp,hp'⟩ := mem_filter.mp hn
    obtain ⟨hn1,hnx⟩ := mem_Icc.mp hi
    by_cases h : n ≤ N
    · exact mem_union_left _ (mem_Icc.mpr ⟨by exact_mod_cast hn1,by exact_mod_cast h⟩)
    apply mem_union_right
    apply mem_survivors.mpr
    constructor
    · simp only [interval,ite_true,mem_Ioc,Int.floor_lt,Int.le_floor,Int.cast_natCast,zero_add]
      exact ⟨by positivity, (Nat.le_floor_iff' (show n ≠ 0 by omega)).mp hnx⟩
    · intro q hq
      obtain ⟨hle,hpr⟩ := (primes_nat N q).mp hq
      rw [survives_iff n q hpr.two_le]
      constructor
      · intro hd
        rcases (Nat.dvd_prime hp).mp hd with he|he <;> have := hpr.two_le <;> omega
      · intro hd
        rcases (Nat.dvd_prime hp').mp hd with he|he <;> have := hpr.two_le <;> omega
  have hh := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injective _ Nat.cast_injective, Int.card_Icc] at hh
  have he : ((↑N : ℤ) + 1 - 1).toNat = N := by omega
  have eq : pairs Nat.Prime x = (T.card:ℝ) := by
    unfold pairs T
    congr 2
    ext
    simp only [mem_filter]
  rw [eq]
  change (T.card:ℝ) ≤ N + (U.card:ℝ)
  exact_mod_cast (show T.card ≤ N + U.card by omega)

end Astra
end Twins
section Cutoff
namespace Astra
open Finset Real

lemma V_step (n : ℕ) (hn : 2 ≤ n) : V n / 3 ≤ V ↑(n+1:ℕ) := by
  by_cases hp : (n+1).Prime
  · have hv : V ↑(n+1:ℕ) = V n * (1 - 2 / (↑(n+1:ℕ):ℝ)) := by
      unfold V
      rw [prime_succ n hp, erase_insert_of_ne (by omega : n+1 ≠ 2), prod_insert, mul_comm]
      simp [primes_nat]
    rw [hv,div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (V_pos _).le
    have ht : (3:ℝ) ≤ ↑(n+1:ℕ) := by exact_mod_cast (show 3 ≤ n+1 by omega)
    have hu : 2 / (↑(n+1:ℕ):ℝ) ≤ 2/3 := by gcongr
    linarith
  · unfold V
    rw [composite_succ n hp]
    exact div_le_self (V_pos _).le (by norm_num)

lemma find_cut (b : ℝ) (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ n : ℕ, 2 ≤ n ∧ b ≤ V n ∧ V ↑(n+1:ℕ) < b := by
  classical
  have hex : ∃ n : ℕ, 2 ≤ n ∧ V n < b := by
    obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (exp (4 / b + 1)))
    obtain ⟨h2,he⟩ := max_lt_iff.mp hn
    have hn2 : 2 ≤ n := by exact_mod_cast h2.le
    refine ⟨n,hn2,?_⟩
    have hu := (lt_log_iff_exp_lt (show (0:ℝ) < n+1 by positivity)).mpr
      (show exp (4 / b + 1) < n+1 by linarith)
    have ht : 4 / b < log ((n:ℝ)+1)^2 := by nlinarith [sq_nonneg (log ((n:ℝ)+1) - 1)]
    have h := (div_lt_iff₀ hb).mp ht
    by_contra! hv
    nlinarith [euler_two n hn2,mul_le_mul_of_nonneg_right hv (sq_nonneg (log ((n:ℝ)+1)))]
  have hs := Nat.find_spec hex
  have hne : Nat.find hex ≠ 2 := by
    intro he
    rw [he] at hs
    have hv : V (↑(2:ℕ):ℝ) = 1 := by unfold V; rw [primes_two]; simp
    exact (not_lt.mpr hb') (hv ▸ hs.2)
  have hn : 2 ≤ Nat.find hex - 1 := by omega
  refine ⟨Nat.find hex - 1, hn, le_of_not_gt (fun h =>
    Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) ⟨hn,h⟩), ?_⟩
  rw [Nat.sub_add_cancel (show 1 ≤ Nat.find hex by omega)]
  exact hs.2

lemma cutoff_size (n : ℕ) (hn : 2 ≤ n) (x : ℝ) (hx : 1 < x)
    (hb : basicB x ≤ V n) : (n:ℝ) * log x ^ 2 ≤ 256 * x := by
  have hx' := log_pos hx
  have h := (mul_le_mul_of_nonneg_right hb (sq_nonneg (log ((n:ℝ)+1)))).trans (euler_two n hn)
  unfold basicB at h
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  have hl := log_nonneg (show 1 ≤ (n:ℝ)+1 by simp)
  have key : 8 * log ((n:ℝ)+1) ≤ log x := by nlinarith
  have h1 : (n:ℝ) ≤ exp (log x / 8) :=
    (show (n:ℝ) ≤ n+1 by linarith).trans
      ((log_le_iff_le_exp (by positivity)).mp (by linarith))
  have h2 : log x ≤ 8 * exp (log x / 8) := by linarith [add_one_le_exp (log x / 8)]
  have h3 : exp (log x / 8)^3 ≤ x := by
    rw [← exp_nat_mul, ← log_le_log_iff (by positivity) (by linarith), log_exp]
    norm_num
    linarith
  calc
    _ ≤ exp (log x / 8) * (8 * exp (log x / 8))^2 := by gcongr
    _ = 64 * exp (log x / 8)^3 := by ring
    _ ≤ _ := by linarith

end Astra
end Cutoff
section Brun

namespace Astra
open Finset Real

lemma pairs_le (P : ℕ → Prop) {x : ℝ} (hx : 0 ≤ x) : pairs P x ≤ x := by
  classical
  unfold pairs
  refine le_trans ?_ (Nat.floor_le hx)
  apply Nat.cast_le.mpr
  exact (card_filter_le _ _).trans (by simp)

theorem brun :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      pairs Nat.Prime x ≤ C * x / (log x)^2 := by
  refine ⟨1024,by norm_num,?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  have hb : 0 < basicB x := by unfold basicB; positivity
  by_cases hu : basicB x ≤ 1
  · obtain ⟨n,hn,hv,hstop⟩ := find_cut _ hb hu
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have he := twoResidue x hx 0 n true twins hn' (twins_ok _)
    rw [twins_W _ hn'] at he
    have hs := brun_cutoff hx0 hb hv (V_step n hn) hstop he
    have hsize := cutoff_size n hn x hx hv
    unfold basicB at hs
    rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hs
    refine (count_twins x n).trans ((le_div_iff₀ (by positivity)).mpr ?_)
    linarith
  · have h := lt_of_not_ge hu
    unfold basicB at h
    rw [div_pow, lt_div_iff₀ (by positivity)] at h
    refine (pairs_le _ hx0.le).trans ((le_div_iff₀ (by positivity)).mpr ?_)
    nlinarith [mul_lt_mul_of_pos_left h hx0]

end Astra
end Brun
section General
namespace Astra
open Finset Real
noncomputable section

def Vk (k : ℕ) (z : ℝ) : ℝ :=
  ∏ q ∈ (primes z).filter (k < ·), (1 - k / (q:ℝ))

lemma Vk_pos (k : ℕ) (z : ℝ) : 0 < Vk k z := by
  apply prod_pos
  intro q hq
  have h : (k:ℝ) < q := by exact_mod_cast (mem_filter.mp hq).2
  exact sub_pos.mpr ((div_lt_one ((Nat.cast_nonneg _).trans_lt h)).mpr h)

lemma Vk_le (k : ℕ) (z : ℝ) : Vk k z ≤ 1 := by
  apply prod_le_one₀
  · intro q hq
    have h : (k:ℝ) < q := by exact_mod_cast (mem_filter.mp hq).2
    exact sub_nonneg.mpr ((div_le_one ((Nat.cast_nonneg _).trans_lt h)).mpr h.le)
  · intro q _
    exact sub_le_self _ (by positivity)

def floorWeight (N : ℕ) : ℝ := ∏ q ∈ primes N, (1 / (q:ℝ))

lemma floorWeight_pos (N : ℕ) : 0 < floorWeight N := by
  apply prod_pos
  intro q hq
  have h := (mem_filter.mp hq).2.pos
  positivity

lemma weight_or_empty {N k : ℕ} {z : ℝ} {R : Classes}
    (hz : z ≤ N) (hR : Admissible k z R) (a x : ℝ) (l : Bool) :
    floorWeight N ≤ W z R ∨ (S a x z l R = 0 ∧ W z R = 0) := by
  by_cases h : ∃ p ∈ primes z, R p = range p
  · obtain ⟨p,hp,he⟩ := h
    exact Or.inr (blocked hp he a x l)
  left
  have sub : primes z ⊆ primes N := by
    intro q hq
    obtain ⟨hr,hp⟩ := mem_filter.mp hq
    have hn := Nat.floor_mono hz
    rw [Nat.floor_natCast] at hn
    exact (primes_nat N q).mpr ⟨(Nat.le_of_lt_succ (mem_range.mp hr)).trans hn,hp⟩
  refine le_trans (b := ∏ q ∈ primes z, 1 / (q:ℝ)) ?_ ?_
  · unfold floorWeight
    rw [← prod_sdiff sub]
    apply mul_le_of_le_one_left (by positivity)
    apply prod_le_one₀
    · intros; positivity
    · intro q hq
      have hp := (mem_filter.mp (mem_sdiff.mp hq).1).2
      exact (div_le_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.pos)
  · apply prod_le_prod₀ (by intros; positivity)
    intro q hq
    have hp : (0:ℝ) < q := by exact_mod_cast (mem_filter.mp hq).2.pos
    have ht : (R q).card < q := by
      apply lt_of_not_ge
      intro he
      exact h ⟨q,hq,eq_of_subset_of_card_le (hR q hq).1 ((card_range q).trans_le he)⟩
    have hh : ((R q).card:ℝ) + 1 ≤ q := by exact_mod_cast ht
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hp]
    linarith

def B (k : ℕ) (A H x : ℝ) := A / log (x/H)^k

lemma ratio_general {k : ℕ} {A H v t p x : ℝ}
    (_hk : 0 < k) (hA : 0 < A) (hH : 0 < H) (hv : 0 < v)
    (ht : 0 < t) (ht' : t < 1) (hpow : (1/(1-t))^(4*k) ≤ 3)
    (hp : 1 < p) (hbound : v * log p ^ k ≤ A * t^k)
    (hx : H < x) (hb : B k A H x < v) :
    H < x/p ∧ B k A H (x/p)^4 ≤ 3 * B k A H x ^4 := by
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
    have h4 := pow_le_pow_left₀ (show 0 ≤ B k A H (x/p) by unfold B; positivity) hq 4
    rw [mul_pow, ← pow_mul, Nat.mul_comm k 4] at h4
    rw [mul_comm (3:ℝ)]
    exact h4.trans (mul_le_mul_of_nonneg_left hpow (by unfold B; positivity))

end
end Astra
end General
section Initial

namespace Astra
open Finset Real
noncomputable section

lemma log_bound_pow {y : ℝ} (hy : 1 < y) {m : ℕ} (hm : 0 < m) :
    log y ^ m ≤ (m:ℝ)^m * y := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ht : log y / m ≤ exp (log y / m) := by linarith [add_one_le_exp (log y / m)]
  have h := (div_le_iff₀ hm').mp ht
  have he : exp (log y / m)^m = y := by
    rw [← exp_nat_mul, mul_div_cancel₀ _ hm'.ne',exp_log (by linarith)]
  refine (pow_le_pow_left₀ (log_pos hy).le h m).trans ?_
  rw [mul_pow,he,mul_comm]

lemma weight_lower {k : ℕ} {z : ℝ} {R : Classes} (hR : Admissible k z R)
    (a x : ℝ) (l : Bool) :
    floorWeight k * Vk k z ≤ W z R ∨ (S a x z l R = 0 ∧ W z R = 0) := by
  by_cases h : ∃ p ∈ primes z, R p = range p
  · obtain ⟨p,hp,he⟩ := h
    exact Or.inr (blocked hp he a x l)
  left
  let T := (primes z).filter (fun p => ¬ k < p)
  have sub : T ⊆ primes k := by
    intro q hq
    obtain ⟨hm,hle⟩ := mem_filter.mp hq
    exact (primes_nat k q).mpr ⟨le_of_not_gt hle,(mem_filter.mp hm).2⟩
  have hsmall : floorWeight k ≤ ∏ q ∈ T, (1 - ((R q).card:ℝ)/q) := by
    unfold floorWeight
    rw [← prod_sdiff sub]
    refine (mul_le_of_le_one_left (by positivity) ?_).trans ?_
    · apply prod_le_one₀ (by intros; positivity)
      intro q hq
      have hp := (mem_filter.mp (mem_sdiff.mp hq).1).2
      exact (div_le_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.pos)
    · apply prod_le_prod₀ (by intros; positivity)
      intro q hq
      have hm := (mem_filter.mp hq).1
      have hp : (0:ℝ) < q := by exact_mod_cast (mem_filter.mp hm).2.pos
      have ht : (R q).card < q := by
        apply lt_of_not_ge
        intro he
        exact h ⟨q,hm,eq_of_subset_of_card_le (hR q hm).1 ((card_range q).trans_le he)⟩
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hp,one_mul,add_comm]
      exact_mod_cast ht
  have hlarge : Vk k z ≤ ∏ q ∈ (primes z).filter (k < ·), (1 - ((R q).card:ℝ)/q) := by
    apply prod_le_prod₀
    · intro q hq
      have hq' := (mem_filter.mp hq).2
      have hpos := (Nat.zero_le k).trans_lt hq'
      exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast hpos)).mpr (by exact_mod_cast hq'.le))
    · intro q hq
      exact sub_le_sub_left (div_le_div_of_nonneg_right
        (by exact_mod_cast (hR q (mem_filter.mp hq).1).2) (by positivity)) _
  unfold W
  rw [← prod_filter_mul_prod_filter_not (primes z) (k < ·),mul_comm (floorWeight k)]
  exact mul_le_mul hlarge hsmall (floorWeight_pos _).le ((Vk_pos _ _).le.trans hlarge)

lemma initial {k : ℕ} (hk : 0 < k) (N : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ n : ℕ, n ≤ N → Estimate k H (B k A H) n (Vk k n) := by
  let m := k * 4
  have hm : 0 < m := by unfold m; omega
  let D := period N
  let w := floorWeight k
  have hw : 0 < w := floorWeight_pos k
  let H := max 1 (D * (m:ℝ)^m / (w*A^4))
  have hH : 1 ≤ H := le_max_left .. 
  have hH0 : 0 < H := by linarith
  refine ⟨H,hH,?_⟩
  intro n hn a x l R hx hR
  have hx0 := hH0.trans hx
  rcases weight_lower hR a x l with hW|⟨hs,hw'⟩
  · change w * Vk k n ≤ W n R at hW
    have hW0 := (mul_pos hw (Vk_pos k n)).trans_le hW
    have hy := (one_lt_div hH0).mpr hx
    have hl := log_pos hy
    have hb : 0 < B k A H x := by unfold B; positivity
    have hV : B k A H x ≤ B k A H x / Vk k n :=
      le_div_self hb.le (Vk_pos _ _) (Vk_le _ _)
    refine (finite_error k n a x l R hx0.le hR).trans ?_
    have hWu : W n R ≤ 1 := by
      apply prod_le_one₀
      · intro q hq
        have hp : (0:ℝ) < q := by exact_mod_cast (mem_filter.mp hq).2.pos
        exact sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast (card_le_card (hR q hq).1).trans (card_range q).le))
      · intros; exact sub_le_self _ (by positivity)
    refine ((mul_le_of_le_one_right (period_pos n).le hWu).trans (period_mono hn)).trans ?_
    calc
      D ≤ x * w * (B k A H x)^4 := by
        have hD : 0 < D := period_pos N
        have hbig : D * (m:ℝ)^m ≤ H * (w*A^4) :=
          (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
        unfold B
        rw [div_pow, ← pow_mul, ← mul_div_assoc]
        apply (le_div_iff₀ (by positivity)).mpr
        calc
          _ ≤ D * ((m:ℝ)^m * (x/H)) :=
            mul_le_mul_of_nonneg_left (log_bound_pow hy hm) hD.le
          _ = D * (m:ℝ)^m * (x/H) := by ring
          _ ≤ H * (w*A^4) * (x/H) := by gcongr
          _ = _ := by field_simp
      _ = x * (w * Vk k n) * ((B k A H x / Vk k n) * (B k A H x)^3) := by
        have hp := Vk_pos k n
        field_simp
      _ ≤ x * W n R * ((B k A H x / Vk k n) * (B k A H x / Vk k n)^3) := by
        have hp := Vk_pos k n
        gcongr
      _ = _ := by ring
  · rw [hs,hw']; simp

theorem uniform_estimate {k : ℕ} (hk : 0 < k) {t A : ℝ} (hA : 0 < A)
    (ht : 0 < t) (ht' : t < 1) (hpow : (1/(1-t))^(4*k) ≤ 3)
    (N : ℕ) (hN : k ≤ N)
    (hlim : ∀ n : ℕ, N ≤ n → Vk k n * log ((n:ℝ)+1)^k ≤ A * t^k) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ z : ℝ, Estimate k H (B k A H) z (Vk k z) := by
  obtain ⟨H,hH,hinit⟩ := initial hk N hA
  have hH0 : 0 < H := by linarith
  have main (n : ℕ) : Estimate k H (B k A H) n (Vk k n) := by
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
        apply advance hH0.le (Vk_pos _ _) hp hkp (by simp [primes_nat]) hy ih
        intro x hx hb
        apply ratio_general hk hA hH0 (Vk_pos _ _) ht ht' hpow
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

end
end Astra
end Initial
