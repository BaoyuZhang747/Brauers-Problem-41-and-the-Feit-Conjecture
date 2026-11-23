import Feit.CarterCoefficientComparisonR18
import Feit.CarterCoefficientQuadraticDescentR16
import Feit.CarterCoefficientSupportSpaceR16

/-! A normalized coefficient operator over K is carried to the literal
supported complex operator by scalar extension followed by the SAME lower
comparison. Its quadratic and rational parameter are preserved. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterNormalizedCoefficientComparisonR18
open CarterCoefficientIntertwinerR15 ParabolicLeviProjectionR13

variable {K G I V : Type*} [Field K] [CharZero K] [Algebra K ℂ]
  [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℂ V]
  (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (ρ : Representation K L (I → K))
  (σ : Representation ℂ L V)
  (e : Representation.Equiv (coordinateScalarExtension (algebraMap K ℂ) ρ) σ)
  (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))
  (S : (Module.End K (I → K))ˣ)
  (hS : ∀ (l : L) (v : I → K), S.val (ρ (inverseLeviAction L n hn l) v) = ρ l (S.val v))

local notation "ρC" => coordinateScalarExtension (algebraMap K ℂ) ρ
local notation "SC" => CarterCoefficientQuadraticDescentR16.mappedUnit S
local notation "hSC" => CarterCoefficientBaseChangeR16.mapped_covariance L ρ n hn S.val hS
local notation "CP" => Representation.coindV P.subtype (inflate P L U hLP hUP hdis hfactor ρ)
local notation "Rσ" => Representation.coind P.subtype (inflate P L U hLP hUP hdis hfactor σ)
local notation "AK" => Representation.IntertwiningMap.toLinearMap
  (coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn S.val hS)

def originalUnit : (Module.End ℂ V)ˣ :=
  CarterCoefficientComparisonR18.coefficientUnit L (ρC) σ e (SC)

include hS in
theorem original_covariance (l : L) (v : V) :
    (originalUnit L ρ σ e S).val (σ (inverseLeviAction L n hn l) v) =
      σ l ((originalUnit L ρ σ e S).val v) := by
  exact CarterCoefficientComparisonR18.coefficient_covariance
    L (ρC) σ e n hn (SC).val (hSC) l v

def originalOperator : Representation.IntertwiningMap Rσ Rσ :=
  coefficientThetaMap P L U hLP hUP hdis hfactor σ n hn
    (originalUnit L ρ σ e S).val (original_covariance L ρ σ e n hn S hS)

def comparison : ℂ ⊗[K] CP ≃ₗ[ℂ] Representation.coindV P.subtype
    (inflate P L U hLP hUP hdis hfactor σ) :=
  (CarterCoefficientBaseChangeR16.coinducedEquiv P L U hLP hUP hdis hfactor ρ).trans
    (CarterCoefficientComparisonR18.coinducedEquiv
      P L U hLP hUP hdis hfactor (ρC) σ e).toLinearEquiv

local notation "E" => comparison P L U hLP hUP hdis hfactor ρ σ e
local notation "B" => originalOperator P L U hLP hUP hdis hfactor ρ σ e n hn S hS

theorem raw_conjugate : (E).conj ((AK).baseChange ℂ) = (B).toLinearMap := by
  change (CarterCoefficientComparisonR18.coinducedEquiv
      P L U hLP hUP hdis hfactor (ρC) σ e).toLinearEquiv.conj
    ((CarterCoefficientBaseChangeR16.coinducedEquiv
      P L U hLP hUP hdis hfactor ρ).conj ((AK).baseChange ℂ)) = _
  rw [CarterCoefficientBaseChangeR16.coefficientTheta_conjugate]
  exact CarterCoefficientComparisonR18.coefficientTheta_conjugate
    P L U hLP hUP hdis hfactor (ρC) σ e n hn (SC).val (hSC)

theorem normalized_conjugate (c : K) :
    (E).conj ((c • AK).baseChange ℂ) = algebraMap K ℂ c • (B).toLinearMap := by
  have hs : (c • AK).baseChange ℂ = algebraMap K ℂ c • (AK).baseChange ℂ := by
    rw [LinearMap.baseChange_smul, algebraMap_smul]
  rw [hs, map_smul, raw_conjugate]

theorem normalized_supported (c : K) :
    algebraMap K ℂ c • B ∈ CarterCoefficientSupportSpaceR16.supportSpace
      P (inflate P L U hLP hUP hdis hfactor σ) n := by
  apply Submodule.smul_mem
  exact CarterCoefficientSupportSpaceR16.coefficient_mem
    P L U hLP hUP hdis hfactor σ n hn
      (originalUnit L ρ σ e S) (original_covariance L ρ σ e n hn S hS)

theorem normalized_quadratic (c : K) (q : ℚ)
    (hquad : (c • AK) ^ 2 = ((q : K) - 1) • (c • AK) + (q : K) • 1) :
    (algebraMap K ℂ c • (B).toLinearMap) ^ 2 =
      ((q : ℂ) - 1) • (algebraMap K ℂ c • (B).toLinearMap) + (q : ℂ) • 1 := by
  have hs (a : K) (A : Module.End K CP) :
      (a • A).baseChange ℂ = algebraMap K ℂ a • A.baseChange ℂ := by
    rw [LinearMap.baseChange_smul, algebraMap_smul]
  have hraw : (E).conjAlgEquiv ℂ ((AK).baseChange ℂ) = (B).toLinearMap :=
    raw_conjugate P L U hLP hUP hdis hfactor ρ σ e n hn S hS
  have h := congrArg (fun A : Module.End K CP => (E).conjAlgEquiv ℂ (A.baseChange ℂ)) hquad
  simpa only [LinearMap.baseChange_pow, LinearMap.baseChange_add, hs,
    LinearMap.baseChange_one, map_pow, map_smul, map_add, map_one,
    map_sub, map_ratCast, hraw] using h

end Feit.CarterNormalizedCoefficientComparisonR18
