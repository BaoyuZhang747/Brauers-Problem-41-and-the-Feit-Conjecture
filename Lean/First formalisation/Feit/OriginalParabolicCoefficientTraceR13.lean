import Feit.OriginalParabolicCoefficientCharacterR13
import Feit.CoefficientBasisTraceR13

/-! Literal traces on the actual coefficient-field coinduced carrier and its
fixed matrix coordinates are the original induced character. -/
noncomputable section
namespace Feit.OriginalParabolicCoefficientTraceR13
open ParabolicLeviProjectionR13 OrdinaryInductionPacketTotalR6
open OriginalParabolicCoefficientModelR13 InvariantLowerFiniteCoverR13

local instance subgroupFintype {B : Type} [Group B] [Finite B]
    (S : Subgroup B) : Fintype S := Fintype.ofFinite _

variable {A V : Type} [Group A] [Fintype A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (H N : Subgroup A) [N.Normal]
  (τ : Representation ℂ (N.subgroupOf H) V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : N.subgroupOf H,
    τ.character (Feit.conjugationAction (N.subgroupOf H) h l) = τ.character l)
  (hB : BrauerRealisationInput (Cover (N.subgroupOf H) τ hinv))
  (P U : Subgroup N) (hLP : H.subgroupOf N ≤ P) (hUP : U ≤ P)
  (hdis : (H.subgroupOf N) ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : H.subgroupOf N, ∃ u : U, (p : N) = l * u)
  [(U.subgroupOf P).Normal]

local notation "K" => cyclotomicClosure
local notation "RP" => inflate P (H.subgroupOf N) U hLP hUP hdis hfactor
  (leviRepresentation H N τ hinv hB)
local notation "RPc" => coordinateScalarExtension (algebraMap K ℂ) RP
local notation "chiInd" => inducedCharacterFunction P
  (fun p => τ.character (intersectionEquiv H N
    (projection P (H.subgroupOf N) U hLP hUP hdis hfactor p)))

theorem coind_character (n : N) :
    ((Representation.coind P.subtype RP).character n : ℂ) = chiInd n := by
  have h := congrFun
    (OriginalParabolicCoefficientCharacterR13.tensor_coind_character
      H N τ hinv hB P U hLP hUP hdis hfactor) n
  change LinearMap.trace ℂ _ ((Representation.coind P.subtype RP n).baseChange ℂ) = _ at h
  rw [LinearMap.trace_baseChange] at h
  exact h

theorem matrix_normal_trace {r : ℕ}
    (e : Representation.coindV P.subtype RP ≃ₗ[K] (Fin r → K)) (n : N) :
    ((Matrix.trace (SemilinearBasisMatrixReturnR13.matrixUnit e
      ((Representation.coind P.subtype RP).asGroupHom n) : Matrix (Fin r) (Fin r) K) : K) : ℂ) =
      chiInd n := by
  rw [CoefficientBasisTraceR13.unit_trace]
  change ((Representation.coind P.subtype RP).character n : ℂ) = chiInd n
  exact coind_character H N τ hinv hB P U hLP hUP hdis hfactor n

theorem matrix_affords {r : ℕ}
    (e : Representation.coindV P.subtype RP ≃ₗ[K] (Fin r → K))
    (χ : Irr N) (hχ : (χ : N → ℂ) = chiInd) (n : N) :
    ((Matrix.trace (SemilinearBasisMatrixReturnR13.matrixUnit e
      ((Representation.coind P.subtype RP).asGroupHom n) : Matrix (Fin r) (Fin r) K) : K) : ℂ) =
      χ n :=
  (matrix_normal_trace H N τ hinv hB P U hLP hUP hdis hfactor e n).trans
    (congrFun hχ.symm n)

end Feit.OriginalParabolicCoefficientTraceR13
