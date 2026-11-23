import Feit.SourceUnequalCentralExponentR6
import Feit.SourceScalarNormalizationR6

/-! A rational scalar change of the actual unequal semisimple lift multiplies
its weighted product by the scalar to the literal rank. Thus its central
weight is unchanged on determinant-one scalars. The integer exponent changes
by a multiple of the rank; the exponent itself is not claimed invariant. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUnequalCentralLiftR6
open FiniteTorusCharacterFourierR3 SourceScalarCentralWeightR6
open SourceScalarDeterminantBridgeR5 SourceScalarDualOrbitsR5
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open SourceUniformEigenvalueProductR6 SourceUnequalCentralProductR6
open SourceUnequalCentralExponentR6 SourceScalarNormalizationR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p)
  (lam : Lˣ) (a b : ℕ) (ha : 0<a) (hb : 0<b) (hstable : Stable φ k lam)
  [Finite (fixedTorus φ (rank k a b).factorial)]

include F ψ h2kp in
theorem eigenvalueProduct_mul (z : Lˣ) :
    eigenvalueProduct k (z*lam)=z^k*eigenvalueProduct k lam := by
  rw [eigenvalueProduct_source k F p ψ (small_coprime k p h2kp),
    eigenvalueProduct_source k F p ψ (small_coprime k p h2kp)]
  simp only [mul_pow,mul_assoc]

theorem weightedNorm_scalar_mul (z : fixedTorus φ 1) :
    weightedNorm L φ (rank k a b).factorial (rank k a b)
      (labels φ k (z.val*lam) (stable_fixed_scalar_mul k L φ lam hstable z)
        F p ψ h2kp a b ha hb) =
      z^(rank k a b) * weightedNorm L φ (rank k a b).factorial (rank k a b)
        (labels φ k lam hstable F p ψ h2kp a b ha hb) := by
  apply Subtype.ext
  change _=z.val^(rank k a b)*_
  rw [weightedNorm_source F L p ψ φ k h2kp (z.val*lam) a b ha hb,
    weightedNorm_source F L p ψ φ k h2kp lam a b ha hb,
    eigenvalueProduct_mul F L p ψ k h2kp lam]
  have halg (u v w : Lˣ) (A B : ℕ) :
      (u*v)^A*(w*(u*v))^B=u^(A+B)*(v^A*(w*v)^B) := by
    apply Units.ext
    simp only [Units.val_mul,Units.val_pow_eq_pow_val,mul_pow,pow_add]
    ring
  simpa only [rank,pow_mul] using
    halg (z.val^k) (eigenvalueProduct k lam) (-1)
      (StaircaseYoungDiagramsR2.staircase a).card (StaircaseYoungDiagramsR2.staircase b).card

variable [IsAlgClosed L] (Q : ℤ) (hφ : ∀x,φ x=x^Q) (hQzero : (Q:L)=0)
  (hQ : ∀d:ℕ,0<d → Q^d≠1 ∧ Q^d≠ -1)

theorem centralWeight_scalar_lift (z c : fixedTorus φ 1) (hc : c.val^(rank k a b)=1) :
    FiniteDualScalarExpressionsR6.centralWeight L φ Q hφ hQ
      (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) c
      (labelsEquiv F L p ψ φ Q hφ hQzero (rank k a b).factorial
        (Nat.factorial_pos _) (rank k a b)
        (labels φ k (z.val*lam) (stable_fixed_scalar_mul k L φ lam hstable z)
          F p ψ h2kp a b ha hb)) =
    FiniteDualScalarExpressionsR6.centralWeight L φ Q hφ hQ
      (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) c
      (labelsEquiv F L p ψ φ Q hφ hQzero (rank k a b).factorial
        (Nat.factorial_pos _) (rank k a b)
        (labels φ k lam hstable F p ψ h2kp a b ha hb)) := by
  have hc' : c^(rank k a b)=1 := Subtype.ext hc
  have hz : dualCharacter F L p ψ φ Q hφ hQzero 1 Nat.one_pos (z^(rank k a b)) c=1 := by
    rw [map_pow,MonoidHom.pow_apply,← map_pow,hc',map_one]
  rw [centralWeight_eq_weightedNorm F L p ψ φ Q hφ hQzero hQ,
    centralWeight_eq_weightedNorm F L p ψ φ Q hφ hQzero hQ,
    weightedNorm_scalar_mul F L p ψ φ k h2kp lam a b ha hb hstable]
  simp only [map_mul,MonoidHom.mul_apply,hz,one_mul]

theorem centralExponent_shift (N k a b : ℕ) (ε t s : ℤ) (hε : ε=1 ∨ ε= -1) :
    centralExponent N k a b ε (t+ε*(k:ℤ)*s) =
      centralExponent N k a b ε t + ε*(rank k a b:ℕ)*s := by
  rcases hε with rfl | rfl <;>
    simp only [centralExponent,productExponent,sourceExponent,rank,Nat.cast_mul,Nat.cast_add] <;> ring

end Feit.SourceUnequalCentralLiftR6
