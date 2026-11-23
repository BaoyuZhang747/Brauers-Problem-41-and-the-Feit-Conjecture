import Feit.ScalarOrbitTranslationR6
import Feit.FiniteNewtonScalarR6
import Feit.FiniteTorusCommonLevelSchurR4

/-! Fixed dual labels under scalar translation of the actual primary
alphabets. The eigenvalue is the product of values of the literal minimal
characters, each raised to the unchanged partition size. It is derived
from finite torus reindexing, norm multiplication and Newton homogeneity. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteDualScalarExpressionsR6
open MvPolynomial FiniteTorusCharacterFourierR3 FiniteTorusNormR3
open FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3 FiniteTorusMinimalCharacterR3
open FiniteDualOrbitPowersR3 FiniteTorusCommonLevelSchurR4
open ScalarOrbitTranslationR6 FiniteNewtonDeterminantR3

section Norm
variable {T : Type*} [CommGroup T] (φ : MulAut T)

theorem norm_inclusion_one (d j : ℕ) (c : fixedTorus φ 1) :
    norm φ d j (DivisorTorusPairingR4.inclusion φ 1 (d*j) (one_dvd _) c) =
      (DivisorTorusPairingR4.inclusion φ 1 d (one_dvd _) c)^j := by
  have hi (k : ℕ) : (φ^k) c.val = c.val := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, fixed_one]
  apply Subtype.ext
  rw [norm_val]
  simp only [DivisorTorusPairingR4.inclusion_val, Subgroup.coe_pow, hi,
    Finset.prod_const, Finset.card_range]

end Norm

section Generic
variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0 < m) (n : ℕ)

def orbitWeight (c : fixedTorus φ 1) (o : BoundedDualOrbits φ m ℂ n) : ℂ :=
  minimalCharacter L φ Q hφ hQ m hm n o
    (DivisorTorusPairingR4.inclusion φ 1 (degree φ m ℂ n o) (one_dvd _) c)

variable (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r))

theorem power_scalar (c : fixedTorus φ 1) (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) :
    alphabetMap φ n c (power L φ Q hφ hQ m hm hfinite n o j) =
      orbitWeight L φ Q hφ hQ m hm n c o ^ j • power L φ Q hφ hQ m hm hfinite n o j := by
  classical
  unfold power
  split
  next hj =>
    let : Finite (fixedTorus φ (degree φ m ℂ n o * j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 hj.1)
    let : Fintype (fixedTorus φ (degree φ m ℂ n o * j)) := Fintype.ofFinite _
    rw [alphabetMap_fourierPower, inflate_apply, norm_inclusion_one, map_pow]
    rfl
  · rw [map_zero, smul_zero]

theorem schur_scalar (c : fixedTorus φ 1) (o : BoundedDualOrbits φ m ℂ n)
    (μ : YoungDiagram) :
    alphabetMap φ n c (schur L φ Q hφ hQ hfinite m hm n o μ) =
      orbitWeight L φ Q hφ hQ m hm n c o ^ μ.card •
        schur L φ Q hφ hQ hfinite m hm n o μ := by
  change ((alphabetMap φ n c).restrictScalars ℚ)
    (diagramExpression (power L φ Q hφ hQ m hm hfinite n o) μ) = _
  rw [map_diagramExpression]
  change diagramExpression (fun j => alphabetMap φ n c
    (power L φ Q hφ hQ m hm hfinite n o j)) μ = _
  simp_rw [power_scalar]
  simp only [MvPolynomial.smul_eq_C_mul, map_pow]
  exact FiniteNewtonScalarR6.diagramExpression_scaled _
    (C (orbitWeight L φ Q hφ hQ m hm n c o)) μ

variable [Finite (fixedTorus φ m)]

def centralWeight (c : fixedTorus φ 1) (lam : Labels φ m ℂ n) : ℂ :=
  ∏ o, orbitWeight L φ Q hφ hQ m hm n c o ^ (lam.val o).card

theorem product_scalar (c : fixedTorus φ 1) (lam : Labels φ m ℂ n) :
    alphabetMap φ n c (product L φ Q hφ hQ hfinite m hm n YoungDiagram.transpose lam) =
      centralWeight L φ Q hφ hQ m hm n c lam •
        product L φ Q hφ hQ hfinite m hm n YoungDiagram.transpose lam := by
  classical
  simp only [product, map_prod, schur_scalar, PartitionShapeEquivalenceR3.card_transpose,
    Finset.prod_smul, centralWeight]

theorem signedProduct_scalar (c : fixedTorus φ 1) (lam : Labels φ m ℂ n) :
    alphabetMap φ n c (signedProduct L φ Q hφ hQ hfinite m hm n YoungDiagram.transpose lam) =
      centralWeight L φ Q hφ hQ m hm n c lam •
        signedProduct L φ Q hφ hQ hfinite m hm n YoungDiagram.transpose lam := by
  unfold signedProduct
  rw [map_smul, product_scalar]
  exact smul_comm _ _ _

end Generic
end Feit.FiniteDualScalarExpressionsR6
