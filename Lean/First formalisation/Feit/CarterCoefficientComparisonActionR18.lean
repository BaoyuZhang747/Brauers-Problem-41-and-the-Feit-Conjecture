import Feit.CarterNormalizedCoefficientComparisonR18

/-! The existing scalar-extension/lower comparison intertwines the actual
right group action. Its representation equivalence has exactly that same
linear map, so commutant transport needs no compatibility premise. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterCoefficientComparisonActionR18
open ParabolicLeviProjectionR13

variable {K G I V : Type*} [Field K] [CharZero K] [Algebra K ℂ]
  [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℂ V]
  (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (ρ : Representation K L (I → K))
  (σ : Representation ℂ L V)
  (e : Representation.Equiv (coordinateScalarExtension (algebraMap K ℂ) ρ) σ)

local notation "ρP" => inflate P L U hLP hUP hdis hfactor ρ
local notation "ρC" => coordinateScalarExtension (algebraMap K ℂ) ρ
local notation "ρPC" => inflate P L U hLP hUP hdis hfactor (ρC)
local notation "σP" => inflate P L U hLP hUP hdis hfactor σ
local notation "CP" => Representation.coindV P.subtype (ρP)
local notation "EB" => CarterCoefficientBaseChangeR16.coinducedEquiv
  (F := ℂ) P L U hLP hUP hdis hfactor ρ
local notation "EC" => CarterCoefficientComparisonR18.coinducedEquiv
  P L U hLP hUP hdis hfactor (ρC) σ e
local notation "E" => CarterNormalizedCoefficientComparisonR18.comparison
  P L U hLP hUP hdis hfactor ρ σ e

theorem comparison_right (g : G) (x : ℂ ⊗[K] CP) :
    E ((Representation.coind P.subtype (ρP) g).baseChange ℂ x) =
      Representation.coind P.subtype (σP) g (E x) := by
  change EC (EB ((Representation.coind P.subtype (ρP) g).baseChange ℂ x)) =
    Representation.coind P.subtype (σP) g (EC (EB x))
  have hb : EB ((Representation.coind P.subtype (ρP) g).baseChange ℂ x) =
      Representation.coind P.subtype (ρPC) g (EB x) :=
    CoinducedScalarExtensionR13.baseChangeEquiv_right P.subtype (ρP) g x
  rw [hb]
  exact LinearMap.congr_fun ((EC).isIntertwining' g) (EB x)

def representationEquiv :
    Representation.Equiv
      (IntegralReduction.baseChange (k := ℂ) (Representation.coind P.subtype (ρP)))
      (Representation.coind P.subtype (σP)) where
  toLinearEquiv := E
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    exact comparison_right P L U hLP hUP hdis hfactor ρ σ e g x

theorem representationEquiv_linear :
    (representationEquiv P L U hLP hUP hdis hfactor ρ σ e).toLinearEquiv = E := rfl

end Feit.CarterCoefficientComparisonActionR18
