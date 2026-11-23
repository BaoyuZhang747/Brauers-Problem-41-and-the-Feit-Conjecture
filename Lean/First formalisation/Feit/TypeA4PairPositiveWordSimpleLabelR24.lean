import Feit.HeightDiagonalRigidityR24
import Feit.TypeA4PairPositiveFactorHeightR23
import Feit.RationalFunctionSeparatingUnitR23
import Feit.TypeA4PairWordRootFieldDescentR22

/-! An already-positive literal word-root with simple label belongs to
the matching original simple-root range. The K_j and scalar factor are
chosen over the original field before extending coefficients. No converse
support-membership rule or word-independent parameterization is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPositiveWordSimpleLabelR24
open TypeA4PairGlueLatticeR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairTorusMatricesR21 TypeA4PairTorusRootConjugationR21
open TypeA4PairQuarterTurnReflectionWordR20 TypeA4PairQuarterTurnUnitR21
open TypeA4PairWordRootCentralizerR22
open TypeA4PairPositiveGeneratedHeightR23 TypeA4PairPositiveSimpleDecompositionR23
open TypeA4PairRootLinearHeightR23 TypeA4PairPositiveFactorHeightR23
open TypeA4PairRootFieldEmbeddingR22 TypeA4PairWordRootFieldDescentR22
open FiniteFieldFixedMatricesR3 RationalFunctionSeparatingUnitR23

attribute [local instance] rootFintype

variable {L : Type*} [Field L]

def heightCharacter (q : Lˣ) (ell : glued →ₗ[ℤ] ℤ) : glued →+ Additive Lˣ where
  toFun x := Additive.ofMul (q ^ ell x)
  map_zero' := by
    apply Additive.toMul.injective
    change q ^ ell 0 = 1
    rw [map_zero, zpow_zero]
  map_add' x y := by
    apply Additive.toMul.injective
    change q ^ ell (x + y) = q ^ ell x * q ^ ell y
    rw [map_add, zpow_add]

theorem heightCharacter_weight (q : Lˣ) (ell : glued →ₗ[ℤ] ℤ) (a : Index) :
    (weight L (heightCharacter q ell) a).val = (q ^ indexHeight ell a).val := by
  cases a with
  | inl j => simp only [weight, indexHeight, zpow_zero, Units.val_one]
  | inr r => rfl

variable (k : Type*) [Field k]

theorem exists_simple_parameter (w : List (Fin 8)) (i j : Fin 8) (a : k)
    (hlabel : wordAction w (basisRoot i).val = (basisRoot j).val)
    (hg : wordRootHom k w i (Multiplicative.ofAdd a) ∈ positiveGenerated k) :
    ∃ b : k, wordRootHom k w i (Multiplicative.ofAdd a) =
      rootHom k j (Multiplicative.ofAdd b) := by
  obtain ⟨c, hc, b, hfac⟩ := exists_factorization k j _ hg
  let e : k →+* RatFunc k := RatFunc.C
  let q : (RatFunc k)ˣ := variableUnit k
  let ell : glued →ₗ[ℤ] ℤ := partialHeight j
  let t : glued →+ Additive (RatFunc k)ˣ := heightCharacter q ell
  let T : (Matrix Index Index (RatFunc k))ˣ := torusUnit (RatFunc k) t
  let C : MulAut (Matrix Index Index (RatFunc k))ˣ := MulAut.conj T
  have hj : ell (basisRoot j).val = 0 := by
    exact (partialHeight_basis j j).trans (if_pos rfl)
  have htj : (t (basisRoot j).val).toMul.val = 1 := by
    change (q ^ ell (basisRoot j).val).val = 1
    rw [hj, zpow_zero, Units.val_one]
  have hfacL : wordRootHom (RatFunc k) w i (Multiplicative.ofAdd (e a)) =
      unitEmbedding e c * rootHom (RatFunc k) j (Multiplicative.ofAdd (e b)) := by
    simpa only [map_mul, unitEmbedding_wordRootHom, unitEmbedding_rootHom] using
      congrArg (unitEmbedding e) hfac
  have hCg : C (wordRootHom (RatFunc k) w i (Multiplicative.ofAdd (e a))) =
      wordRootHom (RatFunc k) w i (Multiplicative.ofAdd (e a)) := by
    change torusUnit (RatFunc k) t * _ * (torusUnit (RatFunc k) t)⁻¹ = _
    rw [torus_wordRootHom_conjugation, hlabel, htj, one_mul]
  have hCx : C (rootHom (RatFunc k) j (Multiplicative.ofAdd (e b))) =
      rootHom (RatFunc k) j (Multiplicative.ofAdd (e b)) := by
    change torusUnit (RatFunc k) t * _ * (torusUnit (RatFunc k) t)⁻¹ = _
    rw [torus_rootHom_conjugation, htj, one_mul]
  have hCc : C (unitEmbedding e c) = unitEmbedding e c := by
    have hh := congrArg C hfacL
    rw [map_mul, hCg, hCx] at hh
    exact mul_right_cancel (hh.symm.trans hfacL)
  change T * unitEmbedding e c * T⁻¹ = unitEmbedding e c at hCc
  have hTc : T * unitEmbedding e c = unitEmbedding e c * T := by
    calc
      T * unitEmbedding e c = (T * unitEmbedding e c * T⁻¹) * T := by
        simp only [mul_assoc, inv_mul_cancel, mul_one]
      _ = unitEmbedding e c * T := congrArg (fun u => u * T) hCc
  have hdiag : T.val = Matrix.diagonal
      (fun a => (q ^ indexHeight ell a).val) := by
    change (torusUnit (RatFunc k) t).val = _
    rw [torusUnit_val]
    apply congrArg Matrix.diagonal
    funext x
    exact heightCharacter_weight q ell x
  have hcomm := congrArg Units.val hTc
  change T.val * (unitEmbedding e c).val = (unitEmbedding e c).val * T.val at hcomm
  rw [hdiag] at hcomm
  have hcL : unitEmbedding e c = 1 := by
    apply HeightDiagonalRigidityR24.eq_one_of_support_diagonal_commutation
      (indexHeight ell) (fun n : ℤ => (q ^ n).val)
      (variableUnit_val_zpow_injective k) (unitEmbedding e c) ?_ hcomm
    intro x y hxy
    have hs := strictHeight_of_mem_factor k j c hc x y hxy
    change e (c.val x y) = (1 : Matrix Index Index (RatFunc k)) x y
    rw [hs]
    by_cases hxy' : x = y
    · subst y
      simp only [Matrix.one_apply_eq, map_one]
    · simp only [Matrix.one_apply_ne hxy', map_zero]
  have hc1 : c = 1 := unitEmbedding_injective e (hcL.trans (map_one (unitEmbedding e)).symm)
  exact ⟨b, by simpa only [hc1, one_mul] using hfac⟩

end Feit.TypeA4PairPositiveWordSimpleLabelR24
