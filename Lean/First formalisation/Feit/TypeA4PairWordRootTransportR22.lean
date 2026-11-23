import Feit.TypeA4PairWordRootCentralizerR22
import Feit.TypeA4PairWeylUnitPowersR21

/-! Literal word operations and coefficient transport of the existing root
parameters. Inverses use the actual fourth-power identity of each simple
matrix unit. Every transformed word is independent of the parameter. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairWordRootTransportR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairSignedWeylActionR21
open TypeA4PairWeylUnitPowersR21 TypeA4PairQuarterTurnUnitR21
open TypeA4QuarterTurnWordCertificateR20 TypeA4PairPositiveLiftReflectionWordR20
open TypeA4PairPositiveLiftUnitR21 TypeA4PairRootParametersR21
open TypeA4PairWordRootCentralizerR22 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedFrobeniusR21 TypeA4PairRootGeneratedCoefficientsR21
open TypeA4PairRootCoefficientActionR21 TypeA4PairMatrixFrobeniusR21
open MatrixGraphFrobeniusR3

attribute [local instance] rootFintype

def inverseWord : List (Fin 8) → List (Fin 8)
  | [] => []
  | i :: w => inverseWord w ++ [i, i, i]

def repeatWord (w : List (Fin 8)) : ℕ → List (Fin 8)
  | 0 => []
  | n + 1 => repeatWord w n ++ w

def positiveLiftWord : List (Fin 8) := reversalWord ++ reflectionWord

section CommRing
variable (k : Type*) [CommRing k]

theorem wordUnit_append (w v : List (Fin 8)) :
    wordUnit k (w ++ v) = wordUnit k v * wordUnit k w := by
  simp only [wordUnit, List.reverse_append, List.map_append, List.prod_append]

theorem wordUnit_inverseWord (w : List (Fin 8)) :
    wordUnit k (inverseWord w) = (wordUnit k w)⁻¹ := by
  induction w with
  | nil => simp only [inverseWord, wordUnit_nil, inv_one]
  | cons i w ih =>
      have ht : wordUnit k [i, i, i] = (simpleUnit k i)⁻¹ := by
        calc
          wordUnit k [i, i, i] = simpleUnit k i ^ 3 := by
            simp only [wordUnit_cons, wordUnit_nil, one_mul, pow_succ, pow_zero]
          _ = (simpleUnit k i)⁻¹ := (eq_inv_iff_mul_eq_one).mpr (by
            simpa only [← pow_succ] using simpleUnit_pow_four k i)
      rw [inverseWord, wordUnit_append, ht, ih, wordUnit_cons, mul_inv_rev]

theorem wordUnit_repeatWord (w : List (Fin 8)) (n : ℕ) :
    wordUnit k (repeatWord w n) = wordUnit k w ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatWord, wordUnit_append, ih, pow_succ']

theorem wordUnit_positiveLiftWord :
    wordUnit k positiveLiftWord = positiveLiftUnit k := by
  rw [positiveLiftWord, wordUnit_append]
  rfl

def wordUnitInRootGroup (w : List (Fin 8)) : rootGenerated k :=
  ⟨wordUnit k w, wordUnit_mem k w⟩

theorem wordUnitInRootGroup_inverseWord (w : List (Fin 8)) :
    wordUnitInRootGroup k (inverseWord w) = (wordUnitInRootGroup k w)⁻¹ := by
  apply Subtype.ext
  exact wordUnit_inverseWord k w

theorem wordUnitInRootGroup_positivePower (n : ℕ) :
    wordUnitInRootGroup k (repeatWord positiveLiftWord n) =
      positiveLiftInRootGroup k ^ n := by
  apply Subtype.ext
  exact (wordUnit_repeatWord k positiveLiftWord n).trans
    (congrArg (fun u => u ^ n) (wordUnit_positiveLiftWord k))

end CommRing

variable (k : Type*) [Field k]

def wordRootInGroup (w : List (Fin 8)) (i : Fin 8) (a : k) : rootGenerated k :=
  ⟨wordRootHom k w i (Multiplicative.ofAdd a), wordRootHom_mem k w i a⟩

theorem coefficients_wordRootHom (σ : k ≃+* k) (w : List (Fin 8))
    (i : Fin 8) (a : k) :
    coefficients σ (wordRootHom k w i (Multiplicative.ofAdd a)) =
      wordRootHom k w i (Multiplicative.ofAdd (σ a)) := by
  simp only [wordRootHom_apply, map_mul, map_inv, coefficients_wordUnit,
    coefficients_rootHom]

theorem coefficientAut_wordUnit (σ : k ≃+* k) (w : List (Fin 8)) :
    coefficientAut k σ (wordUnitInRootGroup k w) = wordUnitInRootGroup k w := by
  apply Subtype.ext
  exact coefficients_wordUnit k σ w

def wordCoefficientAut (σ : k ≃+* k) (v : List (Fin 8)) :
    MulAut (rootGenerated k) :=
  (coefficientAut k σ).trans (MulAut.conj (wordUnitInRootGroup k v))

theorem wordCoefficientAut_root (σ : k ≃+* k) (v w : List (Fin 8))
    (i : Fin 8) (a : k) :
    wordCoefficientAut k σ v (wordRootInGroup k w i a) =
      wordRootInGroup k (w ++ v) i (σ a) := by
  apply Subtype.ext
  change wordUnit k v * coefficients σ
    (wordRootHom k w i (Multiplicative.ofAdd a)) * (wordUnit k v)⁻¹ =
      wordRootHom k (w ++ v) i (Multiplicative.ofAdd (σ a))
  rw [coefficients_wordRootHom]
  simp only [wordRootHom_apply, wordUnit_append, mul_inv_rev, mul_assoc]

theorem wordCoefficientAut_preimage_root (σ : k ≃+* k)
    (v w : List (Fin 8)) (i : Fin 8) (a : k) :
    wordCoefficientAut k σ v
        (wordRootInGroup k (w ++ inverseWord v) i (σ.symm a)) =
      wordRootInGroup k w i a := by
  rw [wordCoefficientAut_root, σ.apply_symm_apply]
  apply Subtype.ext
  change wordRootHom k ((w ++ inverseWord v) ++ v) i (Multiplicative.ofAdd a) =
    wordRootHom k w i (Multiplicative.ofAdd a)
  have hunit : wordUnit k ((w ++ inverseWord v) ++ v) = wordUnit k w := by
    rw [wordUnit_append, wordUnit_append, wordUnit_inverseWord, mul_inv_cancel_left]
  simp only [wordRootHom_apply, hunit]

variable (p : ℕ) [ExpChar k p] [PerfectRing k p]

theorem correctedRootFrobenius_eq_wordCoefficientAut (n : ℕ) :
    correctedRootFrobenius k p n =
      wordCoefficientAut k (iterateFrobeniusEquiv k p 1)
        (inverseWord (repeatWord positiveLiftWord n)) := by
  rw [wordCoefficientAut, wordUnitInRootGroup_inverseWord,
    wordUnitInRootGroup_positivePower]
  rfl

end Feit.TypeA4PairWordRootTransportR22
