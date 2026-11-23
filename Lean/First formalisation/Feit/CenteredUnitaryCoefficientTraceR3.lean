import Feit.CenteredUnitaryCoefficientGroupsR3
import Feit.CenteredUnitaryTraceCharacterR3
import Feit.CayleyInverseTransportR2

/-! Literal trace and theta transport to the coefficient-transformed signed
Hermitian group. The base scalar map and ambient coefficient map form an
actual field diagram. The concrete prime Frobenius specialization constructs
that diagram from the quadratic extension, without assuming form invariance. -/

noncomputable section
namespace Feit.CenteredUnitaryCoefficientTraceR3
open CenteredUnitaryCoefficientGroupsR3 CenteredUnitaryTraceHomR2
open QuadraticFiniteFieldTraceOneR2 CenteredUnitaryCayleyR2
open AllCharacteristicCayleyR2 WeightedMatrixFiltrationR2 WeightedTraceFunctionalR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (τ : K ≃+* K)

omit [Fintype S] [DecidableEq S] in
theorem matrix_map_smul (a : K) (X : SourceMatrix K lengths) :
    (a • X).map τ = τ a • X.map τ := by
  ext i j
  exact map_mul τ a (X i j)

theorem mapped_delta_sum :
    τ (delta F K hquad) + sigma F K hquad (τ (delta F K hquad)) = 1 := by
  rw [sigma_commute, ← map_add, delta_add_sigma, map_one]

/-- Coefficient transport changes the actual Cayley coefficient to tau(delta). -/
theorem map_sourceCayley (u : SourceMatrix K lengths) (hu : IsNilpotent (u - 1)) :
    (sourceCayley F K hquad lengths u).map τ =
      cayley (τ (delta F K hquad)) (sigma F K hquad (τ (delta F K hquad))) (u.map τ) := by
  let f := (matrixEquiv K lengths τ).toRingHom
  have hd := cayley_denominator_isUnit (delta F K hquad)
    (sigma F K hquad (delta F K hquad)) (delta_add_sigma F K hquad) u hu
  change f ((u - 1) * Ring.inverse
    (delta F K hquad • u + sigma F K hquad (delta F K hquad) • (1 : SourceMatrix K lengths))) = _
  rw [map_mul, CayleyInverseTransportR2.map_inverse_of_isUnit f _ hd]
  change (u - 1).map τ * Ring.inverse
    ((delta F K hquad • u + sigma F K hquad (delta F K hquad) • (1 : SourceMatrix K lengths)).map τ) = _
  rw [map_sub_one]
  have hadd (X Y : SourceMatrix K lengths) : (X + Y).map τ = X.map τ + Y.map τ :=
    (matrixEquiv K lengths τ).map_add X Y
  rw [hadd, matrix_map_smul, matrix_map_smul]
  have hone : (1 : SourceMatrix K lengths).map τ = 1 := (matrixEquiv K lengths τ).map_one
  rw [hone, ← sigma_commute]
  rfl

/-- The source degree-two trace is independent of every trace-one Cayley
parameter on the actual transformed U2, including the Frobenius image. -/
theorem trace_cayley_independent (δ ε δ' ε' : K)
    (hsum : δ + ε = 1) (hsum' : δ' + ε' = 1)
    (u : transformedFiltration F K hquad lengths τ 2 (by decide)) :
    Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K * cayley δ ε u.val.val) =
      Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K * cayley δ' ε' u.val.val) := by
  have hu := ((mem_transformedFiltration F K hquad lengths τ 2 (by decide) u.val).mp u.property).2
  have h := traceAgainst_eq_of_sub_mem (CenteredJordanSumR2.weights lengths) (-2) 4
    (by decide) (CenteredJordanSumR2.shiftOperator lengths K) _ _
    (CenteredJordanSumR2.shiftOperator_mem_grade lengths K)
    (cayley_sub_mem_filtration δ ε hsum _ 2 (by decide) u.val.val hu)
  have h' := traceAgainst_eq_of_sub_mem (CenteredJordanSumR2.weights lengths) (-2) 4
    (by decide) (CenteredJordanSumR2.shiftOperator lengths K) _ _
    (CenteredJordanSumR2.shiftOperator_mem_grade lengths K)
    (cayley_sub_mem_filtration δ' ε' hsum' _ 2 (by decide) u.val.val hu)
  exact h.trans h'.symm

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (σ : F ≃ₐ[ZMod p] F)

/-- The transported base-field trace, as an actual group homomorphism. -/
def transformedTraceHom :
    transformedFiltration F K hquad lengths τ 2 (by decide) →* Multiplicative F :=
  σ.toAddMonoidHom.toMultiplicative.comp
    ((traceHom F K hquad lengths).comp
      (filtrationEquiv F K hquad lengths τ 2 (by decide)).symm.toMonoidHom)

@[simp] theorem transformedTraceHom_equiv (u : second F K hquad lengths) :
    (transformedTraceHom F K hquad lengths τ p σ
      (filtrationEquiv F K hquad lengths τ 2 (by decide) u)).toAdd =
        σ (traceHom F K hquad lengths u).toAdd := by
  change σ (traceHom F K hquad lengths
    ((filtrationEquiv F K hquad lengths τ 2 (by decide)).symm
      (filtrationEquiv F K hquad lengths τ 2 (by decide) u))).toAdd = _
  rw [MulEquiv.symm_apply_apply]

variable (hστ : ∀ a : F, τ (algebraMap F K a) = algebraMap F K (σ a))

include hστ in
/-- The transported scalar is exactly the original matrix trace on the
transformed group; no extra K/F field trace is inserted. -/
theorem algebraMap_transformedTraceHom
    (u : transformedFiltration F K hquad lengths τ 2 (by decide)) :
    algebraMap F K (transformedTraceHom F K hquad lengths τ p σ u).toAdd =
      Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K * (u.val.val - 1)) := by
  obtain ⟨v, rfl⟩ := (filtrationEquiv F K hquad lengths τ 2 (by decide)).surjective u
  rw [transformedTraceHom_equiv, ← hστ, algebraMap_traceHom, filtrationEquiv_val]
  have hD := DescendedTraceCharacterTransportR2.shiftOperator_coefficients K lengths τ
  have htrace : τ (Matrix.trace
      (CenteredJordanSumR2.shiftOperator lengths K * (v.val.val - 1))) =
      Matrix.trace ((CenteredJordanSumR2.shiftOperator lengths K * (v.val.val - 1)).map τ) :=
    AddMonoidHom.map_trace τ.toAddMonoidHom _
  rw [htrace, Matrix.map_mul, hD, map_sub_one]

/-- Theta on the actual transformed-form group uses its actual descended trace. -/
def transformedTheta :
    transformedFiltration F K hquad lengths τ 2 (by decide) →* ℂˣ :=
  (FiniteAdditiveCharacterFieldR2.traceLinearCharacter p F).comp
    (transformedTraceHom F K hquad lengths τ p σ)

/-- Prime-field trace invariance proves literal theta compatibility. -/
theorem theta_equiv (u : second F K hquad lengths) :
    transformedTheta F K hquad lengths τ p σ
      (filtrationEquiv F K hquad lengths τ 2 (by decide) u) =
        CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths u := by
  change FiniteAdditiveCharacterFieldR2.traceLinearCharacter p F
    (transformedTraceHom F K hquad lengths τ p σ
      (filtrationEquiv F K hquad lengths τ 2 (by decide) u)) = _
  have he := transformedTraceHom_equiv F K hquad lengths τ p σ u
  have he' : transformedTraceHom F K hquad lengths τ p σ
      (filtrationEquiv F K hquad lengths τ 2 (by decide) u) =
        Multiplicative.ofAdd (σ (traceHom F K hquad lengths u).toAdd) :=
    Multiplicative.toAdd.injective he
  rw [he', TraceAdditiveCharacterTransportR2.traceLinearCharacter_algEquiv]
  rfl

end Feit.CenteredUnitaryCoefficientTraceR3

namespace Feit.CenteredUnitaryPrimeFrobeniusR3
open CenteredUnitaryCoefficientGroupsR3 CenteredUnitaryCoefficientTraceR3

variable (p : ℕ) [Fact p.Prime]
    (F K : Type*) [Field F] [Finite F] [Field K] [Algebra (ZMod p) F] [Algebra F K]
    (hquad : Module.finrank F K = 2)

def baseFrobenius : F ≃ₐ[ZMod p] F :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F

@[simp] theorem baseFrobenius_apply (x : F) : baseFrobenius p F x = x ^ p := by
  simp only [baseFrobenius, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]

/-- The actual p-power automorphism of K, deriving its prime algebra and
finite cardinality from the supplied quadratic extension. -/
def coefficientFrobenius : K ≃+* K := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  let : Algebra (ZMod p) K := ((algebraMap F K).comp (algebraMap (ZMod p) F)).toAlgebra
  exact (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K).toRingEquiv

@[simp] theorem coefficientFrobenius_apply (x : K) :
    coefficientFrobenius p F K hquad x = x ^ p := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  let : Algebra (ZMod p) K := ((algebraMap F K).comp (algebraMap (ZMod p) F)).toAlgebra
  change (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K) x = x ^ p
  simp only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]

theorem frobenius_compatible (a : F) :
    coefficientFrobenius p F K hquad (algebraMap F K a) =
      algebraMap F K (baseFrobenius p F a) := by
  rw [coefficientFrobenius_apply, baseFrobenius_apply, map_pow]

variable {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

def filtrationFrobenius (a : ℤ) (ha : 0 < a) :=
  filtrationEquiv F K hquad lengths (coefficientFrobenius p F K hquad) a ha

@[simp] theorem filtrationFrobenius_val (a : ℤ) (ha : 0 < a)
    (u : CenteredUnitaryFiltrationR2.unitaryFiltration F K hquad lengths a ha)
    (i j : CenteredJordanSumR2.Index lengths) :
    (filtrationFrobenius p F K hquad lengths a ha u).val.val i j = (u.val.val i j) ^ p := by
  exact coefficientFrobenius_apply p F K hquad _

def frobeniusTheta := transformedTheta F K hquad lengths
  (coefficientFrobenius p F K hquad) p (baseFrobenius p F)

theorem frobeniusTheta_equiv (u : CenteredUnitaryTraceHomR2.second F K hquad lengths) :
    frobeniusTheta p F K hquad lengths (filtrationFrobenius p F K hquad lengths 2 (by decide) u) =
      CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths u :=
  theta_equiv F K hquad lengths (coefficientFrobenius p F K hquad) p (baseFrobenius p F) u

theorem frobeniusTheta_trace
    (u : transformedFiltration F K hquad lengths (coefficientFrobenius p F K hquad) 2 (by decide)) :
    algebraMap F K (transformedTraceHom F K hquad lengths
      (coefficientFrobenius p F K hquad) p (baseFrobenius p F) u).toAdd =
        Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K * (u.val.val - 1)) :=
  algebraMap_transformedTraceHom F K hquad lengths (coefficientFrobenius p F K hquad)
    p (baseFrobenius p F) (frobenius_compatible p F K hquad) u

end Feit.CenteredUnitaryPrimeFrobeniusR3
