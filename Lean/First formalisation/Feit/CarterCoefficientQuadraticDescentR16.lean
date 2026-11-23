import Feit.CarterCoefficientBaseChangeR16
import Feit.CarterCoefficientTraceZeroR16
import Feit.QuadraticNormalizationDescentR16
import Feit.CoinductionSupport

/-! The actual coefficient average has a normalizing scalar over its original
field whenever its mapped operator has the positive quadratic. Trace zero and
the scalar-extension comparison are proved from the original operator data. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterCoefficientQuadraticDescentR16
open CarterCoefficientIntertwinerR15 ParabolicLeviProjectionR13
open CarterCoefficientBaseChangeR16 CoinducedTransportBaseChangeR13

variable {K G I : Type*} [Field K] [CharZero K] [Algebra K ℂ]
  [Group G] [Fintype G] [Fintype I] [DecidableEq I]

def mappedUnit (S : (Module.End K (I → K))ˣ) : (Module.End ℂ (I → ℂ))ˣ :=
  Units.map Matrix.toLinAlgEquiv'.toMonoidHom
    (Units.map (algebraMap K ℂ).mapMatrix.toMonoidHom
      (Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom S))

theorem mappedUnit_val (S : (Module.End K (I → K))ˣ) :
    (mappedUnit S : Module.End ℂ (I → ℂ)) = operator (F := ℂ) (S : Module.End K (I → K)) := rfl

variable (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (ρ : Representation K L (I → K))
  (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))
  (T : Module.End K (I → K))
  (hT : ∀ (l : L) (v : I → K), T (ρ (inverseLeviAction L n hn l) v) = ρ l (T v))

local notation "CP" => Representation.coindV P.subtype (inflate P L U hLP hUP hdis hfactor ρ)
local notation "ρC" => coordinateScalarExtension (algebraMap K ℂ) ρ
local notation "CF" => Representation.coindV P.subtype (inflate P L U hLP hUP hdis hfactor ρC)
local notation "AK" => Representation.IntertwiningMap.toLinearMap
  (coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn T hT)
local notation "AF" => Representation.IntertwiningMap.toLinearMap
  (coefficientThetaMap P L U hLP hUP hdis hfactor ρC n hn
    (operator (F := ℂ) T) (CarterCoefficientBaseChangeR16.mapped_covariance L ρ n hn T hT))

theorem scalar_and_quadratic_descend [Nonempty I] (hout : n ∉ P)
    (q : ℚ) (hq : 1 < q) (c : ℂ) (hc : c ≠ 0)
    (hquad : (c • AF) ^ 2 = ((q : ℂ) - 1) • (c • AF) + (q : ℂ) • 1) :
    ∃ cK : K, cK ≠ 0 ∧ algebraMap K ℂ cK = c ∧
      (cK • AK) ^ 2 = ((q : K) - 1) • (cK • AK) + (q : K) • 1 := by
  letI : Nontrivial CP := Function.Injective.nontrivial
    (CoinductionSupport.supportedUnit_injective P (inflate P L U hLP hUP hdis hfactor ρ))
  let e : ℂ ⊗[K] CP ≃ₗ[ℂ] CF := coinducedEquiv P L U hLP hUP hdis hfactor ρ
  have he : e.conj ((AK).baseChange ℂ) = AF :=
    coefficientTheta_conjugate P L U hLP hUP hdis hfactor ρ n hn T hT
  have hzeroC : LinearMap.trace ℂ CF AF = 0 :=
    CarterCoefficientTraceZeroR16.trace_coefficientThetaMap P L U hLP hUP hdis hfactor
      ρC n hn (operator (F := ℂ) T)
      (CarterCoefficientBaseChangeR16.mapped_covariance L ρ n hn T hT) hout
  have hzero : LinearMap.trace K CP AK = 0 := by
    apply (algebraMap K ℂ).injective
    rw [map_zero]
    rw [← he, LinearMap.trace_conj', LinearMap.trace_baseChange] at hzeroC
    exact hzeroC
  have heAlg : e.conjAlgEquiv ℂ ((AK).baseChange ℂ) = AF := he
  have hquad' : (c • (AK).baseChange ℂ) ^ 2 =
      (algebraMap K ℂ (q : K) - 1) • (c • (AK).baseChange ℂ) +
        algebraMap K ℂ (q : K) • (1 : Module.End ℂ (ℂ ⊗[K] CP)) := by
    apply (e.conjAlgEquiv ℂ).injective
    simpa only [map_pow, map_smul, map_add, map_one, heAlg, map_ratCast] using hquad
  have hq0 : (q : K) ≠ 0 := Rat.cast_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one hq))
  have hq1 : (q : K) ≠ 1 := by
    intro h
    apply (ne_of_gt hq)
    exact Rat.cast_injective (by simpa only [Rat.cast_one] using h)
  obtain ⟨cK, hcK, hmap, _, hquadK⟩ :=
    QuadraticNormalizationDescentR16.scalar_and_quadratic_descend AK hzero (q : K) hq0 hq1 c hc hquad'
  exact ⟨cK, hcK, hmap, hquadK⟩

end Feit.CarterCoefficientQuadraticDescentR16
