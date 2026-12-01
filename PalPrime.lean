import Std

/-!
# Digits in a pair of palindromic primes

Questions 2 and 3 of https://math.stackexchange.com/questions/3198101,
listed at https://lefttosolve.com/p/mse-3198101. The main declarations are
`digit_bound`, `size_bound` and `partner_iff`. Checked with Lean 4.22.0.
-/

namespace PalPrime

/-- Interpret a list from units up, or from the leading digit down. -/
def low : List Nat → Nat
  | [] => 0
  | a :: xs => a + 10 * low xs

def high : List Nat → Nat
  | [] => 0
  | a :: xs => a * 10 ^ xs.length + high xs

theorem low_append (xs ys : List Nat) :
    low (xs ++ ys) = low xs + 10 ^ xs.length * low ys := by
  induction xs with
  | nil => simp [low]
  | cons a xs ih => simp [low, ih, Nat.pow_succ]; grind

theorem reverse_value (xs : List Nat) : low xs.reverse = high xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.reverse_cons, low_append, low, high, ih, Nat.mul_comm, Nat.add_comm]

def Digits (xs : List Nat) := ∀ d ∈ xs, d < 10

theorem high_lt (xs : List Nat) (h : Digits xs) : high xs < 10 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun d hd => h d (by simp [hd]))
    have hmul := Nat.mul_le_mul_right (10^xs.length) (show a+1 ≤ 10 by omega)
    simp only [high, List.length_cons, Nat.pow_succ]
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- A raw coefficient list equal to a digit list in both directions is already normalized. -/
theorem unique_both (xs ys : List Nat) (len : xs.length = ys.length)
    (digs : Digits ys) (hl : low xs = low ys) (hh : high xs = high ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using len.symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      have db := digs b (by simp)
      have dt : Digits ys := fun d hd => digs d (by simp [hd])
      have ub := high_lt ys dt
      simp only [low] at hl
      simp only [high, len] at hh
      have le : a ≤ b := by
        apply Nat.le_of_not_gt
        intro gt
        have h := Nat.mul_le_mul_right (10^ys.length) gt
        rw [Nat.succ_mul] at h
        omega
      have eq : a = b := by omega
      subst a
      exact congrArg (List.cons b) (ih ys len dt (by omega) (by omega))

/-- Raw column sums, without carrying. The second list is nonempty. -/
def addCols : List Nat → List Nat → List Nat
  | a :: xs, b :: ys => (a + b) :: addCols xs ys
  | _, _ => []

theorem add_spec (xs ys : List Nat) (h : xs.length = ys.length) :
    (addCols xs ys).length = xs.length ∧
    low (addCols xs ys) = low xs + low ys ∧
    high (addCols xs ys) = high xs + high ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [addCols, low, high]
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      obtain ⟨len,hl,hh⟩ := ih ys h
      simp [addCols, low, high, len, hl, hh, ← h, Nat.add_mul]
      omega

def scale (a : Nat) (xs : List Nat) := xs.map (a * ·)

theorem scale_spec (a : Nat) (xs : List Nat) :
    low (scale a xs) = a * low xs ∧ high (scale a xs) = a * high xs := by
  induction xs with
  | nil => simp [scale, low, high]
  | cons x xs ih =>
    simp only [scale, List.map_cons, low, high, List.length_map]
    change a*x + 10*low (scale a xs) = _ ∧ a*x*10^xs.length + high (scale a xs) = _
    rw [ih.1, ih.2]
    constructor <;> grind

def columns (a b : Nat) (as_ bs : List Nat) : List Nat :=
  match as_ with
  | [] => scale a (b :: bs)
  | x :: xs =>
    let tail := columns x b xs bs
    addCols (scale a (b :: bs) ++ List.replicate (xs.length + 1) 0) (0 :: tail)

theorem high_append (xs ys : List Nat) :
    high (xs ++ ys) = high xs * 10 ^ ys.length + high ys := by
  induction xs with
  | nil => simp [high]
  | cons a xs ih => simp [high, ih, Nat.pow_add]; grind

private theorem zeros (k : Nat) :
    low (List.replicate k 0) = 0 ∧ high (List.replicate k 0) = 0 := by
  induction k with
  | zero => decide
  | succ k ih => simp [List.replicate_succ, low, high, ih]

theorem columns_spec (a b : Nat) (xs ys : List Nat) :
    (columns a b xs ys).length = xs.length + ys.length + 1 ∧
    low (columns a b xs ys) = low (a::xs) * low (b::ys) ∧
    high (columns a b xs ys) = high (a::xs) * high (b::ys) := by
  induction xs generalizing a with
  | nil => simpa [columns, scale, low, high] using scale_spec a (b :: ys)
  | cons x xs ih =>
    obtain ⟨len,hl,hh⟩ := ih x
    unfold columns
    generalize hs : scale a (b::ys) = row
    have sl : row.length = ys.length+1 := by simp [← hs, scale]
    have he := add_spec (row ++ List.replicate (xs.length+1) 0) (0 :: columns x b xs ys)
      (by simp [sl, len]; omega)
    obtain ⟨l,lo,hi⟩ := he
    rw [l,lo,hi]
    rw [low_append, high_append, (zeros _).1, (zeros _).2, ← hs, (scale_spec ..).1, (scale_spec ..).2]
    simp only [low, high, List.length_append, List.length_replicate, scale, List.length_map,
      List.length_cons, Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add] at *
    constructor
    · omega
    · constructor <;> grind


private theorem mod_eleven (xs : List Nat) :
    (10 ^ xs.length * low xs + high xs) % 11 = 0 := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    simp only [List.length_cons, low, high, Nat.pow_succ]
    have eq : 10 ^ xs.length * 10 * (a + 10 * low xs) + (a * 10 ^ xs.length + high xs) =
        11 * (a * 10^xs.length + 9 * (10^xs.length * low xs)) +
        (10^xs.length * low xs + high xs) := by grind
    rw [eq]
    omega

private theorem even_power (k : Nat) : 10 ^ (2*k) % 11 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih]

/-- A palindrome written without leading zeros. -/
structure DecimalPalindrome where
  first : Nat
  rest : List Nat
  positive : 0 < first
  digits : Digits (first :: rest)
  symmetric : (first :: rest).reverse = first :: rest

namespace DecimalPalindrome

def value (p : DecimalPalindrome) := high (p.first :: p.rest)

theorem low_eq (p : DecimalPalindrome) : low (p.first :: p.rest) = p.value := by
  unfold value
  rw [← reverse_value, p.symmetric]

theorem bounds (p : DecimalPalindrome) :
    10 ^ p.rest.length ≤ p.value ∧ p.value < 10 ^ (p.rest.length+1) := by
  constructor
  · have h := Nat.mul_le_mul_right (10^p.rest.length) p.positive
    unfold value
    simp only [high]
    simpa using Nat.le_trans h (Nat.le_add_right _ _)
  · exact high_lt _ p.digits

theorem odd_length (p : DecimalPalindrome) (h : p.value % 11 ≠ 0) :
    p.rest.length % 2 = 0 := by
  have hm := mod_eleven (p.first :: p.rest)
  rw [p.low_eq] at hm
  change (10^(p.rest.length+1) * p.value + p.value) % 11 = 0 at hm
  by_cases he : p.rest.length % 2 = 0
  · exact he
  · have len : p.rest.length+1 = 2*((p.rest.length+1)/2) := by omega
    rw [Nat.add_mod, Nat.mul_mod, len, even_power] at hm
    omega

end DecimalPalindrome

/-- Positive integers at least two whose only positive divisors are one and themselves. -/
def IsPrime (n : Nat) := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

private theorem prime_not_eleven (p : DecimalPalindrome) (hp : IsPrime p.value)
    (hn : 1 ∉ p.first :: p.rest) : p.value % 11 ≠ 0 := by
  intro h
  have hd := hp.2 11 (Nat.dvd_of_mod_eq_zero h)
  have lo := p.low_eq
  simp only [low] at lo
  have hfirst := p.digits p.first (by simp)
  have hne : p.first ≠ 1 := fun e => hn (by simp [e])
  omega

private theorem product_width (p q r : DecimalPalindrome)
    (hp : p.value % 11 ≠ 0) (hq : q.value % 11 ≠ 0) (hr : r.value = p.value * q.value) :
    r.rest.length = p.rest.length + q.rest.length := by
  have hu : ∀ a b : Fin 11, a.val ≠ 0 → b.val ≠ 0 → a.val * b.val % 11 ≠ 0 := by decide
  have hmod := hu ⟨p.value%11, Nat.mod_lt _ (by decide)⟩ ⟨q.value%11, Nat.mod_lt _ (by decide)⟩ hp hq
  have ro := r.odd_length (by rwa [hr, Nat.mul_mod])
  have po := p.odd_length hp
  have qo := q.odd_length hq
  obtain ⟨pl,pu⟩ := p.bounds
  obtain ⟨ql,qu⟩ := q.bounds
  obtain ⟨rl,ru⟩ := r.bounds
  have lo := Nat.lt_of_le_of_lt (Nat.mul_le_mul pl ql) (hr ▸ ru)
  have hi := Nat.lt_of_le_of_lt rl (hr ▸ Nat.mul_lt_mul_of_lt_of_le pu (Nat.le_of_lt qu) (by omega))
  rw [← Nat.pow_add, Nat.pow_lt_pow_iff_right (by decide : 1 < 10)] at lo
  rw [← Nat.pow_add, Nat.pow_lt_pow_iff_right (by decide : 1 < 10)] at hi
  omega

private theorem digits_left (xs ys : List Nat) (len : xs.length = ys.length)
    (h : Digits (addCols xs ys)) : Digits xs := by
  induction xs generalizing ys with
  | nil => simp [Digits]
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      have hh := h (a+b) (by simp [addCols])
      have ht := ih ys (by simpa using len) (fun d hd => h d (by simp [addCols, hd]))
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with eq | hm
      · omega
      · exact ht _ hm

private theorem units_row (a b : Nat) (xs ys : List Nat)
    (hd : Digits (columns a b xs ys)) : Digits (scale a (b :: ys)) := by
  cases xs with
  | nil => exact hd
  | cons x xs =>
    have hl := (columns_spec x b xs ys).1
    have bound := digits_left _ _ (by simp [scale, hl]; omega) hd
    exact fun d h => bound d (List.mem_append_left _ h)

theorem digit_bound (p q r : DecimalPalindrome) (hp : IsPrime p.value) (hq : IsPrime q.value)
    (np : 1 ∉ p.first :: p.rest) (nq : 1 ∉ q.first :: q.rest)
    (prod : r.value = p.value * q.value) :
    ∀ d ∈ q.first :: q.rest, d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by
  have width := product_width p q r (prime_not_eleven p hp np) (prime_not_eleven q hq nq) prod
  obtain ⟨len,lo,hi⟩ := columns_spec p.first q.first p.rest q.rest
  have cols := unique_both _ _ (len.trans (by simp [width])) r.digits
    (lo.trans (by rw [p.low_eq, q.low_eq, r.low_eq, prod])) (hi.trans prod.symm)
  have hd := units_row p.first q.first p.rest q.rest (cols ▸ r.digits)
  intro d h
  have small := hd (p.first*d) (List.mem_map.mpr ⟨d,h,rfl⟩)
  have first_ne : p.first ≠ 1 := fun eq => np (by simp [eq])
  have first_pos := p.positive
  have le := Nat.mul_le_mul_right d (show 2 ≤ p.first by omega)
  have ne : d ≠ 1 := fun eq => nq (eq ▸ h)
  omega

/-- Original question 3, with k = 0 allowed for the one-digit prime 3. -/
theorem size_bound (p q r : DecimalPalindrome) (hp : IsPrime p.value) (hq : IsPrime q.value)
    (np : 1 ∉ p.first :: p.rest) (nq : 1 ∉ q.first :: q.rest)
    (prod : r.value = p.value * q.value) :
    q.value = 2 ∨ ∃ k : Nat, 3 * 10^k ≤ q.value ∧ q.value < 4 * 10^k := by
  have opts := digit_bound p q r hp hq np nq prod q.first (by simp)
  have lo := q.low_eq
  simp only [low] at lo
  have pos := q.positive
  by_cases three : q.first = 3
  · right
    refine ⟨q.rest.length, ?_, ?_⟩
    all_goals unfold DecimalPalindrome.value; simp only [high, three]
    · omega
    · have ht := high_lt q.rest (fun d hd => q.digits d (by simp [hd]))
      omega
  · have even : 2 ∣ q.value := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hq.2 2 even with h | h <;> omega

def Allowed (q : DecimalPalindrome) :=
  ∀ d ∈ q.first :: q.rest, d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 4

def two : DecimalPalindrome :=
  ⟨2, [], by decide, by intro d hd; simp at hd; omega, rfl⟩

private theorem two_prime : IsPrime two.value := by
  change 2 ≤ 2 ∧ ∀ d : Nat, d ∣ 2 → d = 1 ∨ d = 2
  refine ⟨by decide, fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  have : d ≠ 0 := by rintro rfl; simp at hd
  omega

/-- Digitwise doubling gives a palindromic product with the prime 2. -/
theorem double_witness (q : DecimalPalindrome) (h : Allowed q) :
    ∃ r : DecimalPalindrome, r.value = two.value * q.value := by
  let r : DecimalPalindrome := {
    first := 2 * q.first
    rest := scale 2 q.rest
    positive := by have := q.positive; omega
    digits := by
      change Digits ((q.first :: q.rest).map (2 * ·))
      intro d hd
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
      specialize h x hx
      omega
    symmetric := by
      change ((q.first :: q.rest).map (2 * ·)).reverse = (q.first :: q.rest).map (2 * ·)
      rw [← List.map_reverse, q.symmetric]
  }
  exact ⟨r, (scale_spec 2 (q.first :: q.rest)).2⟩

/-- Exactly which primes occur as a factor in at least one pair from the question. -/
theorem partner_iff (q : DecimalPalindrome) (hq : IsPrime q.value) :
    (1 ∉ q.first :: q.rest ∧ ∃ p r : DecimalPalindrome,
        IsPrime p.value ∧ 1 ∉ p.first :: p.rest ∧ r.value = p.value * q.value) ↔ Allowed q := by
  constructor
  · rintro ⟨nq, p, r, hp, np, prod⟩
    exact digit_bound p q r hp hq np nq prod
  · intro h
    obtain ⟨r, hr⟩ := double_witness q h
    exact ⟨fun hd => by have := h 1 hd; omega, two, r, two_prime, by decide, hr⟩

#print axioms partner_iff
#print axioms digit_bound
#print axioms size_bound

end PalPrime
