import Mathlib

open scoped BigOperators

/-!
For the probability on the open range N > m, we use the published Pfaffian
formula (4.4), (5.25). The entries of Lemma 4.3 are given by (4.8)–(4.12)
and (5.1)–(5.3), with white and black endpoints in Corollary 4.2 order.
The executable definitions below follow RomikCylinderPfaffian.lean
and NormalizedPfaffian.lean from TrureTuring.
-/

/-- The common denominator of the paired factors and the (5.1) summand. -/
private def AkyaziZavadskiRomik.denominator (x : ℚ) (a : ℕ) : ℚ := 4 * x ^ 2 - (a : ℚ) ^ 2

/-- The paired product in (4.12) and (5.1). -/
private def AkyaziZavadskiRomik.paired (x : ℚ) (c : ℕ) : ℚ :=
  ∏ a ∈ Finset.Ico 1 c, (x ^ 2 - (a : ℚ) ^ 2) / AkyaziZavadskiRomik.denominator x a

/-- The Catalan number, in the standard binomial representation. -/
private def AkyaziZavadskiRomik.catalan (n : ℕ) : ℚ := (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℕ)

/-- The continuation of the signed (p(N-1,N-c,0)) in (4.12). -/
private def AkyaziZavadskiRomik.p (x : ℚ) (c : ℕ) : ℚ :=
  ((-1 : ℚ) ^ c * (3 * (c : ℚ) - 1) * AkyaziZavadskiRomik.catalan (c - 1) / 2) *
    AkyaziZavadskiRomik.paired x c

/-- Equation (5.2). -/
private def AkyaziZavadskiRomik.X0 (a j : ℚ) : ℚ :=
  3 * a ^ 3 * (3 * j - 1) + 3 * a ^ 2 * (3 * j ^ 2 - 8 * j + 3) +
    a * (-17 * j ^ 2 + 19 * j - 6) - 2 * j * (2 * j - 1) * (j - 1)

/-- Equation (5.3). -/
private def AkyaziZavadskiRomik.X1 (a j : ℚ) : ℚ :=
  -12 * a ^ 3 - 6 * a ^ 2 * (4 * j - 3) -
    2 * a * (12 * j ^ 2 - 10 * j - 1) - 2 * (3 * j + 2) * (2 * j - 1) * (j - 1)

/-- Products over signed integer endpoints, including zero and the empty product. -/
private def AkyaziZavadskiRomik.integerProduct (lo hi : ℤ) : ℚ :=
  ∏ t ∈ Finset.Icc lo hi, (t : ℚ)

private def AkyaziZavadskiRomik.summand (x : ℚ) (a b j : ℕ) : ℚ :=
  ((-1 : ℚ) ^ (j + 1) * AkyaziZavadskiRomik.catalan (a - 1) *
      ((j : ℚ) * AkyaziZavadskiRomik.X0 a j + x ^ 2 * AkyaziZavadskiRomik.X1 a j) * j *
      (2 * a - b - 2).factorial * (a + j - 2).factorial * (2 * j).factorial /
    (4 * (j + 1).factorial * (2 * a - j - 2).factorial * j.factorial *
      (2 * (j : ℚ) - 1))) *
    (1 / AkyaziZavadskiRomik.denominator x j) *
    AkyaziZavadskiRomik.integerProduct ((a : ℤ) - 2 * b + 2) ((a : ℤ) - 2 * j - 1) *
    AkyaziZavadskiRomik.paired x j

/-- All of the bracket in (5.1). -/
private def AkyaziZavadskiRomik.bracket (x : ℚ) (a b : ℕ) : ℚ :=
  ((a : ℚ) + 1) * AkyaziZavadskiRomik.integerProduct ((a : ℤ) - 2 * b + 2) (2 * (a : ℤ) - b - 2) +
    ∑ j ∈ Finset.Ico 1 b, AkyaziZavadskiRomik.summand x a b j

/-- Equation (5.1), for `1 ≤ b < a`. -/
private def AkyaziZavadskiRomik.Hlower (x : ℚ) (a b : ℕ) : ℚ :=
  ((-1 : ℚ) ^ (a - 1) * (3 * (a : ℚ) - 1) * (3 * (b : ℚ) - 1) *
    ((a : ℚ) - b) / (2 * (a + b).factorial)) *
    AkyaziZavadskiRomik.paired x a * AkyaziZavadskiRomik.bracket x a b

/-- Proposition 5.1, with skew extension and zero diagonal. -/
private def AkyaziZavadskiRomik.H (x : ℚ) (a b : ℕ) : ℚ :=
  if b < a then AkyaziZavadskiRomik.Hlower x a b
  else if a < b then -AkyaziZavadskiRomik.Hlower x b a
  else 0

/-- The paper's binomial convention for an integer lower index. -/
private def AkyaziZavadskiRomik.binomial (n : ℕ) (i : ℤ) : ℚ :=
  if i < 0 then 0 else (Nat.choose n i.toNat : ℚ)

private def AkyaziZavadskiRomik.whiteIndices (r : ℕ) : Finset ℕ := Finset.Icc (r + 2) (2 * r + 2)
private def AkyaziZavadskiRomik.blackIndices (r : ℕ) : Finset ℕ := Finset.Icc 1 (2 * r + 2)

private def AkyaziZavadskiRomik.whiteWeight (r c : ℕ) : ℚ :=
  AkyaziZavadskiRomik.binomial (c - 1) (2 * (r : ℤ) - c + 2)

private def AkyaziZavadskiRomik.blackWeight (r c : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (2 * r + 3 - c), AkyaziZavadskiRomik.binomial c (2 * (r : ℤ) - c - m + 2)

private def AkyaziZavadskiRomik.edgeDelta (r s : ℕ) : ℚ := if r = s then 1 else 0

/-- Equation (4.8). -/
private def AkyaziZavadskiRomik.f11 (x : ℚ) (r s : ℕ) : ℚ :=
  ∑ a ∈ AkyaziZavadskiRomik.whiteIndices r, ∑ b ∈ AkyaziZavadskiRomik.whiteIndices s,
    AkyaziZavadskiRomik.H x a b *
      AkyaziZavadskiRomik.whiteWeight r a * AkyaziZavadskiRomik.whiteWeight s b

/-- Equation (4.9). -/
private def AkyaziZavadskiRomik.f00 (x : ℚ) (r s : ℕ) : ℚ :=
  (∑ a ∈ AkyaziZavadskiRomik.blackIndices r, ∑ b ∈ AkyaziZavadskiRomik.blackIndices s,
    AkyaziZavadskiRomik.H x a b *
      AkyaziZavadskiRomik.blackWeight r a * AkyaziZavadskiRomik.blackWeight s b) +
    (∑ a ∈ AkyaziZavadskiRomik.blackIndices r, AkyaziZavadskiRomik.p x a * AkyaziZavadskiRomik.blackWeight r a) -
    (∑ b ∈ AkyaziZavadskiRomik.blackIndices s, AkyaziZavadskiRomik.p x b * AkyaziZavadskiRomik.blackWeight s b) -
    (Int.sign ((s : ℤ) - r) : ℚ)

/-- Equation (4.10). -/
private def AkyaziZavadskiRomik.f10 (x : ℚ) (r s : ℕ) : ℚ :=
  (∑ a ∈ AkyaziZavadskiRomik.whiteIndices r, ∑ b ∈ AkyaziZavadskiRomik.blackIndices s,
    AkyaziZavadskiRomik.H x a b *
      AkyaziZavadskiRomik.whiteWeight r a * AkyaziZavadskiRomik.blackWeight s b) +
    (∑ a ∈ AkyaziZavadskiRomik.whiteIndices r,
      AkyaziZavadskiRomik.p x a * AkyaziZavadskiRomik.whiteWeight r a) +
    AkyaziZavadskiRomik.edgeDelta r s

/-- Equation (4.11). -/
private def AkyaziZavadskiRomik.f01 (x : ℚ) (r s : ℕ) : ℚ := -AkyaziZavadskiRomik.f10 x s r

/-- The entries of Lemma 4.3 in the order of Corollary 4.2:
(w₀, b₀, …, wₘ₋₁, bₘ₋₁). -/
def AkyaziZavadskiRomik.cylinderMatrix (m : ℕ) (x : ℚ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℚ :=
  fun i j =>
    if i.val % 2 = 0 then
      if j.val % 2 = 0 then AkyaziZavadskiRomik.f11 x (i.val / 2) (j.val / 2)
      else AkyaziZavadskiRomik.f10 x (i.val / 2) (j.val / 2)
    else
      if j.val % 2 = 0 then AkyaziZavadskiRomik.f01 x (i.val / 2) (j.val / 2)
      else AkyaziZavadskiRomik.f00 x (i.val / 2) (j.val / 2)

/-- The unique representative convention for listings: orient each pair increasingly,
then order pairs by their first endpoint. -/
def AkyaziZavadskiRomik.normalizedListings (n : ℕ) : Finset (Equiv.Perm (Fin (2 * n))) :=
  (Finset.univ : Finset (Equiv.Perm (Fin (2 * n)))).filter (fun σ =>
      (∀ i : Fin n, σ ⟨2 * i.val, by omega⟩ < σ ⟨2 * i.val + 1, by omega⟩) ∧
      ∀ i j : Fin n, i < j → σ ⟨2 * i.val, by omega⟩ < σ ⟨2 * j.val, by omega⟩)

/-- The Pfaffian as defined in the source: the sum, over the partitions of `[2n]` into
two-element subsets `{σ(2i), σ(2i+1)}`, of the sign of the listing permutation `σ` times the
product of the paired entries. Each partition is listed once, with increasing pairs ordered by
their first elements. -/
def AkyaziZavadskiRomik.pfaffian {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : R :=
  ∑ σ ∈ AkyaziZavadskiRomik.normalizedListings n,
    ((Equiv.Perm.sign σ : ℤ) : R) *
      ∏ i : Fin n, A (σ ⟨2 * i.val, by omega⟩) (σ ⟨2 * i.val + 1, by omega⟩)

/-- Akyazi-Zavadski, Berestycki and Chhita, Conjecture 1.3, equation (1.2). -/
def wishpool_target_prop : Prop :=
  ∀ R : ℕ → RatFunc ℚ,
    (∀ m N : ℕ, 1 ≤ m → m < N →
      RatFunc.eval (RingHom.id ℚ) (N : ℚ) (R m) =
        AkyaziZavadskiRomik.pfaffian (AkyaziZavadskiRomik.cylinderMatrix m (N : ℚ))) →
    ∀ k : ℕ, 2 ≤ k →
      RatFunc.eval (RingHom.id ℚ) (k : ℚ) (R k) =
        RatFunc.eval (RingHom.id ℚ) (k : ℚ) (R (k - 1))
