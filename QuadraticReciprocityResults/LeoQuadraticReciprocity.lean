import Mathlib.Algebra.CharP.Invertible
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Wilson

/-!
# Alternative proof of quadratic reciprocity

This file proves QR with the method we discussed in class.
-/
namespace LeoQuadraticReciprocity

variable {p q : ℕ}

/-- Units modulo `p * q` whose canonical representative is strictly below half of `p * q`. -/
private noncomputable abbrev leftSubset : Finset (ZMod (p * q))ˣ :=
  {k | (k.val.val : ℚ) < (p * q : ℚ) / 2}.toFinite.toFinset

/-- Pairs of units whose first component has canonical representative strictly below `p / 2`. -/
private noncomputable abbrev rightSubset : Finset ((ZMod p)ˣ × (ZMod q)ˣ) :=
  {ab | (ab.fst.val.val : ℚ) < (p : ℚ) / 2}.toFinite.toFinset

private lemma leftSubset.mem_iff (k : (ZMod (p * q))ˣ) :
    k ∈ leftSubset ↔ (k.val.val : ℚ) < (p * q : ℚ) / 2 :=
  Set.Finite.mem_toFinset _

private lemma rightSubset.mem_iff (r : (ZMod p)ˣ × (ZMod q)ˣ) :
    r ∈ rightSubset ↔ (r.1.val.val : ℚ) < (p : ℚ) / 2 :=
  Set.Finite.mem_toFinset _

variable [instPp : Fact p.Prime] [instPq : Fact q.Prime] (hpq : p ≠ q)

private lemma prime_mod_two_of_ne_two (hne : p ≠ 2) : p % 2 = 1 :=
  Nat.odd_iff.mp (instPp.out.odd_of_ne_two hne)

private lemma neg_one_ne_one_of_ne_two (hne : p ≠ 2) : (-1 : ZMod p) ≠ 1 := by
  have : Fact (2 < p) := ⟨instPp.out.two_le.lt_of_ne hne.symm⟩
  exact ZMod.neg_one_ne_one

private lemma cast_lt_half_iff_le_half {n : ℕ} (hn : n % 2 = 1) (i : ℕ) :
    (i : ℚ) < (n : ℚ) / 2 ↔ i ≤ n / 2 := by
  rw [lt_div_iff₀ (by norm_num)]
  norm_cast
  omega

include hpq in
private lemma coprime_pq : p.Coprime q :=
  (Nat.coprime_primes instPp.out instPq.out).mpr hpq

include hpq in
private lemma natCast_ne_zero_of_distinct_primes : (q : ZMod p) ≠ 0 :=
  ((ZMod.isUnit_iff_coprime q p).mpr (coprime_pq hpq).symm).ne_zero

include hpq in
private lemma isUnit_legendreSym : IsUnit (legendreSym p q) := by
  apply Int.isUnit_iff.mpr
  apply legendreSym.eq_one_or_neg_one
  rw [Int.cast_natCast]
  exact natCast_ne_zero_of_distinct_primes hpq

private lemma half_factorial_sq (hp : p ≠ 2) :
    (Nat.factorial (p / 2) : ZMod p) ^ 2 = (-1) ^ (p / 2 + 1) := by
  have h := ZMod.factorial_eq_neg_one_pow_mul_half_factorial_sq (instPp.out.odd_of_ne_two hp)
  have hp1 : (p - 1) / 2 = p / 2 := by
    have := prime_mod_two_of_ne_two hp
    omega
  rw [ZMod.wilsons_lemma, hp1] at h
  rw [pow_succ (-1 : ZMod p)]
  rcases neg_one_pow_eq_or (ZMod p) (p / 2) with hs | hs <;> rw [hs] at h ⊢ <;>
    first | linear_combination -h | linear_combination h

/-- A sign is determined by its product with another sign modulo an odd prime. -/
private lemma eq_of_cast_mul_eq_one {r : ℕ} [Fact r.Prime] (hr : r ≠ 2) {x a : ℤ}
    (hx : IsUnit x) (ha : IsUnit a) (h : (x : ZMod r) * a = 1) : a = x := by
  rcases Int.isUnit_iff.mp hx with rfl | rfl <;> rcases Int.isUnit_iff.mp ha with rfl | rfl <;>
    simp_all [neg_one_ne_one_of_ne_two hr]


/-! ## The CRT isomorphism typed for the multiplicative group -/
def crt_mul : (ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ := by
  let φ' := (ZMod.chineseRemainder (coprime_pq hpq))
  exact (Units.mapEquiv φ'.toMulEquiv).trans MulEquiv.prodUnits

namespace crt_mul

/-- `crt_mul` commutes with negation. -/
lemma neg (x : (ZMod (p * q))ˣ) : crt_mul hpq (-x) = -crt_mul hpq x := by
  let φ' := (ZMod.chineseRemainder (coprime_pq hpq))
  apply Prod.ext <;> apply Units.ext
  · exact congrArg Prod.fst (φ'.map_neg x.val)
  · exact congrArg Prod.snd (φ'.map_neg x.val)

/-- The first component of `crt_mul k` is `k` reduced modulo `p`. -/
lemma fst (k : (ZMod (p * q))ˣ) :
    ((crt_mul hpq k).1 : ZMod p) = (k.val.val : ZMod p) := by
  change (ZMod.cast k.val : ZMod p × ZMod q).1 = _
  rw [Prod.fst_zmod_cast, ZMod.cast_eq_val]

/-- The second component of `crt_mul k` is `k` reduced modulo `q`. -/
lemma snd (k : (ZMod (p * q))ˣ) :
    ((crt_mul hpq k).2 : ZMod q) = (k.val.val : ZMod q) := by
  change (ZMod.cast k.val : ZMod p × ZMod q).2 = _
  rw [Prod.snd_zmod_cast, ZMod.cast_eq_val]

end crt_mul

@[simp]
lemma val_neg_unit_zmod_mul (k : (ZMod (p * q))ˣ) :
    (-k).val.val = p * q - k.val.val := by
  let : Fact (1 < p * q) := ⟨by nlinarith [instPp.out.one_lt, instPq.out.one_lt]⟩
  exact ZMod.val_neg_of_ne_zero (n := p * q) k.val

/-- Exercise 10.4: let `λ : (ℤ/pq)ˣ → (ℤ/p)ˣ × (ℤ/q)ˣ`
be the canonical isomorphism mapping `k` to `(k, k)`.
Prove that for every `(a, b) ∈ R` there is a unique `k ∈ L` such that `λ(k) = ±(a, b)`. -/
lemma crt_preimage_uniqueness (a : (ZMod p)ˣ) (b : (ZMod q)ˣ) :
    ∃! k ∈ leftSubset, crt_mul hpq k = (a, b) ∨ crt_mul hpq k = -(a, b) := by
  let φ := crt_mul hpq
  let k' := φ.symm (a, b)
  have hval_neg_k : ((-k').val.val : ℚ) = (p * q : ℚ) - k'.val.val := by
    rw [val_neg_unit_zmod_mul k', Nat.cast_sub (ZMod.val_le _),
      ZMod.natCast_val, Nat.cast_mul]
  -- First, the preimage cannot be pq/2 because it implies WLOG p = 2 and q = k',
  -- which contradicts that k' is a unit
  have hne : k'.val.val ≠ (p * q : ℚ) / 2 := by
    intro h
    rw [←mul_left_inj_of_invertible (c := 2)] at h
    simp only [not_false_eq_true, ne_eq, OfNat.ofNat_ne_zero, isUnit_iff_ne_zero,
      IsUnit.div_mul_cancel] at h
    have h : k'.val.val * 2 = p * q := mod_cast h
    apply_fun (· % (p * q)) at h
    rw [←ZMod.natCast_eq_natCast_iff',
      Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id_eq, Nat.cast_ofNat,
      CharP.cast_eq_zero, Units.mul_right_eq_zero] at h
    have hdiv : p * q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p * q)).mp h
    have hpq_le_two : p * q ≤ 2 := Nat.le_of_dvd (by norm_num) hdiv
    nlinarith [instPp.out.one_lt, instPq.out.one_lt]
  -- Then, the choice of k is the obvious one
  -- and uniqueness holds by isomorphism injectivity
  simp only [leftSubset.mem_iff]
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · use k'
    constructor
    · constructor -- existence
      · exact hlt -- k ∈ L
      · left; exact MulEquiv.apply_symm_apply φ (a, b) -- equality
    · rintro y ⟨hymem, hPos | hNeg⟩
      · apply φ.injective
        rw [hPos, MulEquiv.apply_symm_apply]
      · exfalso
        have hy_eq_neg : y = -k' := by
          apply φ.injective
          rw [hNeg, crt_mul.neg, MulEquiv.apply_symm_apply]
        rw [hy_eq_neg] at hymem
        linarith
  · use -k'
    constructor
    · constructor
      · linarith
      · right
        rw [crt_mul.neg, MulEquiv.apply_symm_apply]
    · rintro y ⟨hymem, hPos | hNeg⟩ -- this is the exact mirror of the lt case
      · exfalso
        have hy_eq_pos : y = k' := by
          apply φ.injective
          rw [hPos, MulEquiv.apply_symm_apply]
        rw [hy_eq_pos] at hymem
        linarith
      · apply φ.injective
        rw [hNeg, crt_mul.neg, MulEquiv.apply_symm_apply]

/-- `n` if `p ∤ n`, and `1` otherwise: multiples of `p` contribute `1` instead of `0`. -/
private def skipZero (p n : ℕ) : ZMod p := if (n : ZMod p) = 0 then 1 else n

namespace skipZero

private lemma zero : skipZero p 0 = 1 := ite_eq_left Nat.cast_zero

private lemma add_self (n : ℕ) : skipZero p (p + n) = skipZero p n := by
  unfold skipZero
  rw [Nat.cast_add, ZMod.natCast_self, zero_add]

private lemma of_ne_zero {n : ℕ} (hn : (n : ZMod p) ≠ 0) : skipZero p n = n :=
  ite_eq_right hn

private lemma of_lt {n : ℕ} (hn0 : 0 < n) (hnp : n < p) : skipZero p n = n := by
  apply of_ne_zero
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hn0 hnp

/-- Each complete block of length `p` contributes `-1` (Wilson). -/
private lemma prod_range_prime : ∏ i ∈ Finset.range p, skipZero p i = -1 := by
  rw [Finset.prod_range_eq_mul_Ico _ instPp.out.pos, zero, one_mul]
  trans ∏ i ∈ Finset.Ico 1 p, (i : ZMod p)
  · apply Finset.prod_congr rfl
    intro i hi
    rcases Finset.mem_Ico.mp hi with ⟨hi0, hip⟩
    exact of_lt hi0 hip
  · exact ZMod.prod_Ico_one_prime p

private lemma prod_range_half {h : ℕ} (hp : p = 2 * h + 1) :
    ∏ i ∈ Finset.range (h + 1), skipZero p i = (Nat.factorial h : ZMod p) := by
  rw [Finset.prod_range_succ', zero, mul_one,
    ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  exact of_lt (by positivity) (by omega)

private lemma prod_range_blocks {h : ℕ} (hp : p = 2 * h + 1) (t : ℕ) :
    ∏ i ∈ Finset.range (p * t + (h + 1)), skipZero p i =
      (-1 : ZMod p) ^ t * (Nat.factorial h : ZMod p) := by
  induction t with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add, pow_zero, one_mul]
    exact prod_range_half hp
  | succ t ih =>
    rw [mul_add_one, Nat.add_comm (p * t) p, Nat.add_assoc, Finset.prod_range_add,
      prod_range_prime]
    simp_rw [add_self]
    rw [ih, pow_succ]
    ring

private lemma prod_range {h m N : ℕ} (hp : p = 2 * h + 1) (hN : N = p * m + h) :
    ∏ i ∈ Finset.range (N + 1), skipZero p i = (-1 : ZMod p) ^ m * (Nat.factorial h : ZMod p) := by
  rw [hN, Nat.add_assoc]
  exact prod_range_blocks hp m

include hpq in
/-- The multiples of `q` up to `N` are `0, q, ..., h * q`. -/
private lemma prod_multiples {h m N : ℕ} (hp : p = 2 * h + 1) (hq : q = 2 * m + 1)
    (hN : N = p * m + h) :
    ∏ n ∈ (Finset.range (N + 1)).filter (q ∣ ·), skipZero p n =
      (q : ZMod p) ^ h * (Nat.factorial h : ZMod p) := by
  have hN' : N = q * h + m := by
    rw [hN, hp, hq]
    ring
  have hbij : ∏ n ∈ (Finset.range (N + 1)).filter (q ∣ ·), skipZero p n =
      ∏ j ∈ Finset.range (h + 1), skipZero p (q * j) := by
    symm
    refine Finset.prod_bij (fun j _ => q * j) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjq := Nat.mul_le_mul_left q hj'
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨j, rfl⟩⟩
      omega
    · intro i hi j hj hij
      exact Nat.eq_of_mul_eq_mul_left instPq.out.pos hij
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn, hd⟩
      obtain ⟨j, rfl⟩ := hd
      have hn' := Finset.mem_range.mp hn
      have hj : j < h + 1 := by
        by_contra hj
        nlinarith [hN', hq, Nat.mul_le_mul_left q (not_lt.mp hj)]
      exact ⟨j, Finset.mem_range.mpr hj, rfl⟩
    · intro j hj
      rfl
  rw [hbij, Finset.prod_range_succ', mul_zero, zero, mul_one]
  trans ∏ j ∈ Finset.range h, (q : ZMod p) * ((j + 1 : ℕ) : ZMod p)
  · apply Finset.prod_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    have hc : ((q * (j + 1) : ℕ) : ZMod p) ≠ 0 := by
      rw [Nat.cast_mul]
      apply mul_ne_zero (natCast_ne_zero_of_distinct_primes hpq)
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by positivity) (by omega)
    rw [of_ne_zero hc, Nat.cast_mul]
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]

end skipZero

namespace leftSubset

private lemma coprime_mul_iff_not_dvd (n : ℕ) : n.Coprime (p * q) ↔ ¬p ∣ n ∧ ¬q ∣ n := by
  rw [Nat.coprime_comm, Nat.coprime_mul_iff_left,
    instPp.out.coprime_iff_not_dvd, instPq.out.coprime_iff_not_dvd]

/-- Separate the numbers coprime to `pq` from the multiples of `q`;
multiples of `p` contribute `1`. -/
private lemma prod_coprime_mul_multiples (N : ℕ) :
    (∏ n ∈ (Finset.range (N + 1)).filter (·.Coprime (p * q)), (n : ZMod p)) *
        ∏ n ∈ (Finset.range (N + 1)).filter (q ∣ ·), skipZero p n =
      ∏ n ∈ Finset.range (N + 1), skipZero p n := by
  simp only [Finset.prod_filter]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro n hn
  by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n <;>
    simp [skipZero, coprime_mul_iff_not_dvd, ZMod.natCast_eq_zero_iff, hpn, hqn]

/-- Units below `pq / 2` are the numbers up to `N = (pq - 1) / 2` coprime to `pq`. -/
private lemma prod_eq_prod_coprime {N : ℕ} (hN : 2 * N + 1 = p * q) :
    ∏ k ∈ @leftSubset p q, (k.val.val : ZMod p) =
      ∏ n ∈ (Finset.range (N + 1)).filter (·.Coprime (p * q)), (n : ZMod p) := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero instPp.out.ne_zero instPq.out.ne_zero⟩
  have hcut (n : ℕ) : (n : ℚ) < (p * q : ℚ) / 2 ↔ n < N + 1 := by
    rw [← Nat.cast_mul, cast_lt_half_iff_le_half (n := p * q) (by omega)]
    omega
  refine Finset.prod_bij (fun k _ => k.val.val) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((hcut _).mp ((leftSubset.mem_iff k).mp hk)),
        ZMod.val_coe_unit_coprime k⟩
  · intro x hx y hy hxy
    exact Units.ext ((ZMod.val_injective (p * q)) hxy)
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn, hc⟩
    have hnN := Finset.mem_range.mp hn
    have hnlt : n < p * q := by omega
    let u := ZMod.unitOfCoprime n hc
    have hu : u.val.val = n := ZMod.val_natCast_of_lt hnlt
    have humem : u ∈ leftSubset := by
      rw [leftSubset.mem_iff, hu]
      exact (hcut n).mpr hnN
    exact ⟨u, humem, hu⟩
  · intro k hk
    rfl

include hpq in
@[simp]
lemma prod_mod_p (hq : q ≠ 2) : (∏ k ∈ @leftSubset p q, (k.val.val : ZMod p))
    * (legendreSym p q) = (-1) ^ (q / 2) := by
  -- The case p = 2 is immediate: the only unit is 1.
  by_cases hp : p = 2
  · subst p
    have hu (k : (ZMod (2 * q))ˣ) : (k.val.val : ZMod 2) = 1 := by
      apply Odd.natCast_zmod_two
      apply Nat.coprime_two_right.mp
      exact (Nat.coprime_mul_iff_right.mp (ZMod.val_coe_unit_coprime k)).1
    simp [legendreSym.eq_pow, hu, (instPq.out.odd_of_ne_two hq).natCast_zmod_two]
  obtain ⟨h, hh⟩ : ∃ h, p = 2 * h + 1 := ⟨p / 2, by have := prime_mod_two_of_ne_two hp; omega⟩
  obtain ⟨m, hm⟩ : ∃ m, q = 2 * m + 1 := ⟨q / 2, by have := prime_mod_two_of_ne_two hq; omega⟩
  obtain ⟨N, hN⟩ : ∃ N, N = p * m + h := ⟨_, rfl⟩
  have hN2 : 2 * N + 1 = p * q := by
    rw [hN, hm]
    nlinarith [hh]
  have hsplit := prod_coprime_mul_multiples (p := p) (q := q) N
  rw [← prod_eq_prod_coprime hN2, skipZero.prod_multiples hpq hh hm hN,
    skipZero.prod_range hh hN] at hsplit
  have hh2 : p / 2 = h := by omega
  have hm2 : q / 2 = m := by omega
  have hleg : (legendreSym p q : ZMod p) = (q : ZMod p) ^ h := by
    rw [← Int.cast_natCast (R := ZMod p) q, legendreSym.eq_pow, hh2]
  have hfact : (Nat.factorial h : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial instPp.out]
    omega
  rw [hleg, hm2]
  apply mul_right_cancel₀ hfact
  simpa only [mul_assoc] using hsplit

include hpq in
@[simp]
lemma prod_mod_q (hp : p ≠ 2) : (∏ k ∈ @leftSubset p q, (k.val.val : ZMod q))
    * (legendreSym q p) = (-1) ^ (p / 2) := by
  convert prod_mod_p (p := q) (q := p)
    (hpq := hpq.symm) (hq := hp) using 2
  let F (n : {n : ℕ // n ≠ 0}) : ZMod q := by
    letI : NeZero n.val := ⟨n.property⟩
    exact ∏ k ∈ (Set.toFinite
      {k : (ZMod n.val)ˣ |
        (k.val.val : ℚ) < (n.val : ℚ) / 2}).toFinset,
      (k.val.val : ZMod q)
  simp only [leftSubset, ←Nat.cast_mul]
  change
    F ⟨p * q, Nat.mul_ne_zero instPp.out.ne_zero instPq.out.ne_zero⟩ =
    F ⟨q * p, Nat.mul_ne_zero instPq.out.ne_zero instPp.out.ne_zero⟩
  exact congrArg F (Subtype.ext (Nat.mul_comm p q))

end leftSubset

namespace rightSubset

lemma prod_eq {M : Type} [CommMonoid M]
    (hp : p ≠ 2) (f : ZMod p → ZMod q → M) :
    (∏ r ∈ @rightSubset p q, f (r.1 : ZMod p) (r.2 : ZMod q)) =
      ∏ i ∈ Finset.Ico 1 (p / 2 + 1),
        ∏ j ∈ Finset.Ico 1 q, f i j := by
  have hhalf := cast_lt_half_iff_le_half (prime_mod_two_of_ne_two hp)
  rw [← Finset.prod_product']
  refine Finset.prod_bij
    (fun r _ => (r.1.val.val, r.2.val.val)) ?_ ?_ ?_ ?_
  · intro r hr
    have hi := (hhalf _).mp ((rightSubset.mem_iff r).mp hr)
    have hi0 := ZMod.val_pos.mpr (Units.ne_zero r.1)
    have hj0 := ZMod.val_pos.mpr (Units.ne_zero r.2)
    have hjq := ZMod.val_lt r.2.val
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, hjq⟩⟩
  · intro r hr s hs hrs
    apply Prod.ext
    · exact Units.ext ((ZMod.val_injective p) (congrArg Prod.fst hrs))
    · exact Units.ext ((ZMod.val_injective q) (congrArg Prod.snd hrs))
  · rintro ⟨i, j⟩ hij
    rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
    rcases Finset.mem_Ico.mp hi with ⟨hi0, hi1⟩
    rcases Finset.mem_Ico.mp hj with ⟨hj0, hjq⟩
    have hip : i < p := by omega
    have hci : i.Coprime p :=
      ((instPp.out.coprime_iff_not_dvd).mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) hip)).symm
    have hcj : j.Coprime q :=
      ((instPq.out.coprime_iff_not_dvd).mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) hjq)).symm
    let a := ZMod.unitOfCoprime i hci
    let b := ZMod.unitOfCoprime j hcj
    have ha : a.val.val = i := ZMod.val_natCast_of_lt hip
    refine ⟨(a, b), ?_, Prod.ext ha (ZMod.val_natCast_of_lt hjq)⟩
    simp only [rightSubset.mem_iff, ha]
    exact (hhalf i).mpr (by omega)
  · intro r hr
    simp only [ZMod.natCast_zmod_val]

lemma prod_fst (hp : p ≠ 2) (hq : q ≠ 2) :
    ∏ r ∈ @rightSubset p q, (r.1 : ZMod p) = (-1) ^ ((p / 2 + 1) * (q / 2)) := by
  have hq1 : q - 1 = 2 * (q / 2) := by
    have := prime_mod_two_of_ne_two hq
    omega
  rw [prod_eq hp (fun a _ => a)]
  simp only [Finset.prod_const, Nat.card_Ico, Finset.prod_pow]
  rw [← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial, hq1, pow_mul, half_factorial_sq hp,
    ← pow_mul]

@[simp]
lemma prod_snd (hp : p ≠ 2) :
    ∏ r ∈ @rightSubset p q, (r.2 : ZMod q) = (-1) ^ (p / 2) := by
  rw [prod_eq hp (fun _ b => b)]
  simp only [ZMod.prod_Ico_one_prime, Finset.prod_const,
    Nat.card_Ico, Nat.add_sub_cancel]

private lemma neg_mem_iff (hp : p ≠ 2) (r : (ZMod p)ˣ × (ZMod q)ˣ) :
    -r ∈ rightSubset ↔ r ∉ @rightSubset p q := by
  have hodd := prime_mod_two_of_ne_two hp
  rw [mem_iff, mem_iff, cast_lt_half_iff_le_half hodd, cast_lt_half_iff_le_half hodd]
  change (-r.1.val).val ≤ p / 2 ↔ ¬r.1.val.val ≤ p / 2
  have : NeZero r.1.val := ⟨Units.ne_zero r.1⟩
  rw [ZMod.val_neg_of_ne_zero]
  omega

/-- The element of `{r, -r}` that lies in `rightSubset`. -/
private noncomputable def rep (r : (ZMod p)ˣ × (ZMod q)ˣ) : (ZMod p)ˣ × (ZMod q)ˣ :=
  if r ∈ rightSubset then r else -r

private lemma rep_mem (hp : p ≠ 2) (r : (ZMod p)ˣ × (ZMod q)ˣ) : rep r ∈ rightSubset := by
  by_cases hr : r ∈ rightSubset <;>
    simp only [rep, hr, neg_mem_iff hp, ↓reduceIte, not_false_eq_true]

private lemma rep_neg (hp : p ≠ 2) (r : (ZMod p)ˣ × (ZMod q)ˣ) : rep (-r) = rep r := by
  by_cases hr : r ∈ rightSubset <;>
    simp only [rep, hr, neg_mem_iff hp, ↓reduceIte, not_true_eq_false, not_false_eq_true, neg_neg]

private lemma eq_rep_or (r : (ZMod p)ˣ × (ZMod q)ˣ) : r = rep r ∨ r = -rep r := by
  by_cases hr : r ∈ rightSubset <;> simp only [rep, hr, ↓reduceIte, neg_neg, true_or, or_true]

include hpq in
/-- By CRT uniqueness, `k ↦ rep (crt_mul k)` is a bijection from `leftSubset` to `rightSubset`. -/
private lemma prod_rep_crt_mul (hp : p ≠ 2) {M : Type} [CommMonoid M]
    (f : (ZMod p)ˣ × (ZMod q)ˣ → M) :
    ∏ k ∈ leftSubset, f (rep (crt_mul hpq k)) = ∏ r ∈ rightSubset, f r := by
  refine Finset.prod_bij (fun k _ => rep (crt_mul hpq k)) ?_ ?_ ?_ ?_
  · intro k hk
    exact rep_mem hp _
  · intro k hk l hl hkl
    obtain ⟨_, _, huniq⟩ :=
      crt_preimage_uniqueness hpq (rep (crt_mul hpq k)).1 (rep (crt_mul hpq k)).2
    have hl' := eq_rep_or (crt_mul hpq l)
    rw [← hkl] at hl'
    exact (huniq k ⟨hk, eq_rep_or _⟩).trans (huniq l ⟨hl, hl'⟩).symm
  · intro r hr
    obtain ⟨k, ⟨hk, hkr⟩, _⟩ := crt_preimage_uniqueness hpq r.1 r.2
    use k, hk
    rcases hkr with hkr | hkr
    <;> [rw [hkr]; rw [hkr, rep_neg hp]]
    <;> exact ite_eq_left hr
  · intro k hk
    rfl

end rightSubset

namespace leftSubset

include hpq in
/-- For `f` odd, the products of `f ∘ crt_mul` over `leftSubset` and of `f` over `rightSubset`
agree up to a sign that does not depend on `f`. -/
private lemma prod_crt_mul_of_odd (hp : p ≠ 2) {R : Type} [CommRing R]
    (f : (ZMod p)ˣ × (ZMod q)ˣ → R) (hf : ∀ r, f (-r) = -f r) :
    ∏ k ∈ leftSubset, f (crt_mul hpq k) =
      ((∏ k ∈ leftSubset, (if crt_mul hpq k ∈ rightSubset then 1 else -1 : ℤ) : ℤ) :
        R) * ∏ r ∈ rightSubset, f r := by
  rw [← rightSubset.prod_rep_crt_mul hpq hp f, Int.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k hk
  unfold rightSubset.rep
  rw [apply_ite f, apply_ite Int.cast, ite_mul_ite, Int.cast_one, one_mul, Int.cast_neg,
    Int.cast_one, neg_one_mul, hf, neg_neg, ite_id]

end leftSubset

include hpq in
lemma prod_left_right_common_sign (hp : p ≠ 2) :
    ∃ e ∈ ({1, -1} : Set ℤ),
      (∏ k ∈ @leftSubset p q, (k.val.val : ZMod p)) =
        (e : ZMod p) * ∏ r ∈ @rightSubset p q, (r.1 : ZMod p) ∧
      (∏ k ∈ @leftSubset p q, (k.val.val : ZMod q)) =
        (e : ZMod q) * ∏ r ∈ @rightSubset p q, (r.2 : ZMod q) := by
  have hsign : IsUnit
      (∏ k ∈ leftSubset, (if crt_mul hpq k ∈ rightSubset then 1 else -1 : ℤ)) := by
    apply IsUnit.prod_iff.mpr
    intro k _
    split_ifs <;> simp
  use ∏ k ∈ leftSubset, (if crt_mul hpq k ∈ rightSubset then 1 else -1 : ℤ),
    Int.isUnit_iff.mp hsign
  constructor
  · simpa only [crt_mul.fst hpq] using
      leftSubset.prod_crt_mul_of_odd hpq hp (fun r => (r.1 : ZMod p)) fun _ => rfl
  · simpa only [crt_mul.snd hpq] using
      leftSubset.prod_crt_mul_of_odd hpq hp (fun r => (r.2 : ZMod q)) fun _ => rfl

include hpq in
/-- Modulo `q`, the common sign is `legendreSym q p`. -/
private lemma legendreSym_q_eq_sign (hp : p ≠ 2) (hq : q ≠ 2) {e : ℤ} (he : IsUnit e)
    (hQe : (∏ k ∈ @leftSubset p q, (k.val.val : ZMod q)) =
      (e : ZMod q) * ∏ r ∈ @rightSubset p q, (r.2 : ZMod q)) :
    legendreSym q p = e := by
  have h := leftSubset.prod_mod_q hpq hp
  rw [hQe, rightSubset.prod_snd hp] at h
  apply eq_of_cast_mul_eq_one hq he (isUnit_legendreSym hpq.symm)
  apply mul_right_cancel₀ (pow_ne_zero (p / 2) (by norm_num : (-1 : ZMod q) ≠ 0))
  linear_combination h

include hpq in
/-- Modulo `p`, the common sign times `(-1) ^ (p / 2 * (q / 2))` is `legendreSym p q`. -/
private lemma legendreSym_p_eq_sign (hp : p ≠ 2) (hq : q ≠ 2) {e : ℤ} (he : IsUnit e)
    (hPe : (∏ k ∈ @leftSubset p q, (k.val.val : ZMod p)) =
      (e : ZMod p) * ∏ r ∈ @rightSubset p q, (r.1 : ZMod p)) :
    legendreSym p q = e * (-1) ^ (p / 2 * (q / 2)) := by
  have h := leftSubset.prod_mod_p hpq hq
  rw [hPe, rightSubset.prod_fst hp hq, add_mul, one_mul, pow_add] at h
  apply eq_of_cast_mul_eq_one hp (he.mul (isUnit_one.neg.pow _)) (isUnit_legendreSym hpq)
  apply mul_left_cancel₀ (pow_ne_zero (q / 2) (by norm_num : (-1 : ZMod p) ≠ 0))
  push_cast
  linear_combination h

include hpq in
/-- **The Law of Quadratic Reciprocity**: if `p` and `q` are distinct odd primes, then
`(q / p) * (p / q) = (-1)^((p-1)(q-1)/4)`. -/
theorem quadratic_reciprocity (hp : p ≠ 2) (hq : q ≠ 2) :
    legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2)) := by
  obtain ⟨e, he, hPe, hQe⟩ := prod_left_right_common_sign hpq hp
  have hunit : IsUnit e := Int.isUnit_iff.mpr he
  rw [legendreSym_q_eq_sign hpq hp hq hunit hQe, legendreSym_p_eq_sign hpq hp hq hunit hPe,
    ←mul_assoc]
  rcases he with rfl | rfl <;> simp

end LeoQuadraticReciprocity
