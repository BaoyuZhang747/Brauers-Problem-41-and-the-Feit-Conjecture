import Feit.CarterCoefficientIntertwinerR15
import Feit.CarterThetaCoefficientEmbeddingR16

/-! Canonical scalar extension carries the actual coefficient-intertwiner
average on the original coinduced carrier to the same average with mapped
coefficients. Both its mapped covariance and tensor naturality are derived. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterCoefficientBaseChangeR16
open CarterCoefficientIntertwinerR15 ParabolicLeviProjectionR13
open CoinducedScalarExtensionR13 CoinducedTransportBaseChangeR13
open CarterThetaCoefficientEmbeddingR16 RadicalAverageTranslationR14

variable {K F G I : Type*} [Field K] [Field F] [Algebra K F]
  [CharZero K] [CharZero F] [Group G] [Fintype G]
  [Fintype I] [DecidableEq I]

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

theorem theta_map (U : Subgroup G) (n : G) (f : G → I → K) :
    mapFunction (F := F) (theta (K := K) U n f) =
      theta (K := F) U n (mapFunction f) := by
  simpa only [CarterThetaCoefficientReturnR14.rationalTheta, Rat.cast_one, one_smul] using
    (rationalTheta_map (F := F) U n 1 f)

theorem coefficientTheta_map (U : Subgroup G) (n : G)
    (T : Module.End K (I → K)) (f : G → I → K) :
    mapFunction (F := F) (coefficientTheta U n T f) =
      coefficientTheta U n (operator (F := F) T) (mapFunction f) := by
  funext x
  change (fun i => algebraMap K F (T (theta (K := K) U n f x) i)) =
    operator T (theta (K := F) U n (mapFunction f) x)
  rw [← operator_apply]
  exact congrArg (operator (F := F) T) (congrFun (theta_map (F := F) U n f) x)

variable (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (ρ : Representation K L (I → K))
  (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))
  (T : Module.End K (I → K))
  (hT : ∀ (l : L) (v : I → K), T (ρ (inverseLeviAction L n hn l) v) = ρ l (T v))

include hT in
theorem mapped_covariance (l : L) (v : I → F) :
    operator T (coordinateScalarExtension (algebraMap K F) ρ (inverseLeviAction L n hn l) v) =
      coordinateScalarExtension (algebraMap K F) ρ l (operator T v) := by
  have hlin : T.comp (ρ (inverseLeviAction L n hn l)) = (ρ l).comp T :=
    LinearMap.ext (hT l)
  have hmat := congrArg
    (fun f : Module.End K (I → K) => (LinearMap.toMatrix' f).map (algebraMap K F)) hlin
  simp only [LinearMap.toMatrix'_comp, Matrix.map_mul] at hmat
  have hF : (operator (F := F) T).comp
      (coordinateScalarExtension (algebraMap K F) ρ (inverseLeviAction L n hn l)) =
      (coordinateScalarExtension (algebraMap K F) ρ l).comp (operator (F := F) T) := by
    apply LinearMap.toMatrix'.injective
    simpa only [LinearMap.toMatrix'_comp, operator, LinearMap.toMatrix'_toLin',
      toMatrix_coordinateScalarExtension] using hmat
  exact congrArg (fun f : Module.End F (I → F) => f v) hF

local notation "ρP" => inflate P L U hLP hUP hdis hfactor ρ
local notation "ρF" => coordinateScalarExtension (algebraMap K F) ρ
local notation "ρPF" => inflate P L U hLP hUP hdis hfactor ρF
local notation "CP" => Representation.coindV P.subtype ρP
local notation "CF" => Representation.coindV P.subtype ρPF

def coinducedEquiv : F ⊗[K] CP ≃ₗ[F] CF :=
  baseChangeEquiv P.subtype ρP

theorem coinducedEquiv_tmul (s : F) (f : CP) :
    (coinducedEquiv (F := F) P L U hLP hUP hdis hfactor ρ (TensorProduct.tmul K s f)).val =
      s • mapFunction f.val := by
  funext x i
  exact baseChangeEquiv_tmul P.subtype ρP s f x i

local notation "AK" => Representation.IntertwiningMap.toLinearMap
  (coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn T hT)
local notation "AF" => Representation.IntertwiningMap.toLinearMap
  (coefficientThetaMap P L U hLP hUP hdis hfactor ρF n hn
    (operator T) (CarterCoefficientBaseChangeR16.mapped_covariance L ρ n hn T hT))

theorem coefficientTheta_natural (t : F ⊗[K] CP) :
    coinducedEquiv P L U hLP hUP hdis hfactor ρ ((AK).baseChange F t) =
      AF (coinducedEquiv P L U hLP hUP hdis hfactor ρ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul s f =>
      rw [LinearMap.baseChange_tmul]
      apply Subtype.ext
      change (coinducedEquiv P L U hLP hUP hdis hfactor ρ (TensorProduct.tmul K s (AK f))).val =
        coefficientTheta U n (operator (F := F) T)
          ((coinducedEquiv P L U hLP hUP hdis hfactor ρ (TensorProduct.tmul K s f)).val)
      simp only [coinducedEquiv_tmul, map_smul]
      exact congrArg (fun g : G → I → F => s • g) (coefficientTheta_map U n T f.val)
  | add x y hx hy => simp only [map_add, hx, hy]

theorem coefficientTheta_conjugate :
    (coinducedEquiv (F := F) P L U hLP hUP hdis hfactor ρ).conj ((AK).baseChange F) = AF := by
  apply LinearMap.ext
  intro f
  rw [LinearEquiv.conj_apply_apply]
  rw [coefficientTheta_natural, LinearEquiv.apply_symm_apply]

end Feit.CarterCoefficientBaseChangeR16
