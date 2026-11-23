import Feit.DividedQuadraticRootUnitsR21

/-! The adjacent-root product identity over any commutative coefficient ring.
The hypotheses are integral operator identities; no division by two is used. -/
namespace Feit.AdjacentDividedQuadraticProductR22

open DividedQuadraticRootUnitsR21

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

theorem value_mul_value (X Y P Q : A)
    (hXX : X * X = (2 : k) • P) (hYY : Y * Y = (2 : k) • Q)
    (hXP : X * P = 0) (hYQ : Y * Q = 0)
    (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hSx : P * Y + Y * P = X * Y * X)
    (hSy : Q * X + X * Q = Y * X * Y)
    (hXYP : X * Y * P = 0) (hYXQ : Y * X * Q = 0)
    (s t : k) :
    value X P s * value Y Q t =
      value (X * Y - Y * X) (-(X * Q * X)) (s * t) *
        value Y Q t * value X P s := by
  let Z := X * Y - Y * X
  let D := -(X * Q * X)
  have hZX : Z * X = P * Y - Y * P := by
    dsimp only [Z]
    rw [sub_mul, mul_assoc Y X X, hXX, mul_smul_comm, ← hSx]
    module
  have hZY : Z * Y = X * Q - Q * X := by
    dsimp only [Z]
    rw [sub_mul, mul_assoc X Y Y, hYY, mul_smul_comm, ← hSy]
    module
  have hZP : Z * P = 0 := by
    dsimp only [Z]
    rw [sub_mul, hXYP, mul_assoc Y X P, hXP, mul_zero, sub_self]
  have hZQ : Z * Q = 0 := by
    dsimp only [Z]
    rw [sub_mul, hYXQ, mul_assoc X Y Q, hYQ, mul_zero, sub_zero]
  have hZYX : Z * Y * X = -D := by
    rw [hZY, sub_mul, mul_assoc Q X X, hXX, mul_smul_comm,
      hQP, smul_zero, sub_zero]
    simp only [D, neg_neg]
  have hZYP : Z * Y * P = 0 := by
    rw [hZY, sub_mul, mul_assoc X Q P, hQP, mul_zero,
      mul_assoc Q X P, hXP, mul_zero, sub_self]
  have hZXQ : Z * X * Q = 0 := by
    rw [hZX, sub_mul, mul_assoc P Y Q, hYQ, mul_zero,
      mul_assoc Y P Q, hPQ, mul_zero, sub_self]
  have hD : D = -(Z * Y * X) := by rw [hZYX, neg_neg]
  have hDX : D * X = 0 := by
    dsimp only [D]
    rw [neg_mul, mul_assoc (X * Q) X X, hXX, mul_smul_comm,
      mul_assoc X Q P, hQP, mul_zero, smul_zero, neg_zero]
  have hDP : D * P = 0 := by
    dsimp only [D]
    rw [neg_mul, mul_assoc (X * Q) X P, hXP, mul_zero, neg_zero]
  have hDQ : D * Q = 0 := by
    calc
      D * Q = -(Z * (Y * X * Q)) := by
        rw [hD]
        simp only [neg_mul, mul_assoc]
      _ = 0 := by rw [hYXQ, mul_zero, neg_zero]
  have hDY : D * Y = 0 := by
    calc
      D * Y = -(Z * (Y * X * Y)) := by
        rw [hD]
        simp only [neg_mul, mul_assoc]
      _ = -(Z * (Q * X + X * Q)) := by rw [← hSy]
      _ = -((Z * Q) * X + (Z * X) * Q) := by
        simp only [mul_add, mul_assoc]
      _ = 0 := by rw [hZQ, zero_mul, hZXQ, add_zero, neg_zero]
  change value X P s * value Y Q t =
    value Z D (s * t) * value Y Q t * value X P s
  simp only [value, mul_add, add_mul, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm]
  simp only [hPQ, hQP, hZP, hZQ, hDX, hDY, hDP, hDQ,
    hZYX, hZYP, zero_mul, smul_zero, add_zero]
  simp only [hZX, hZY]
  dsimp only [Z]
  module

end Feit.AdjacentDividedQuadraticProductR22
