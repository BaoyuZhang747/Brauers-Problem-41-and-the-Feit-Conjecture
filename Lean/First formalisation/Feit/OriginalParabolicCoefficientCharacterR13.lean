import Feit.OriginalParabolicCoefficientModelR13
import Feit.ParabolicInducedCharacterR13
import Feit.CoinducedRadicalBaseChangeR13

/-! The SAME lower coefficient model gives the original induced character.
The mapped coinduced irreducibility required by normalized radical inversion
is derived from the original irreducible induced character. -/
noncomputable section
namespace Feit.OriginalParabolicCoefficientCharacterR13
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

theorem mapped_inflated_character (p : P) :
    Representation.character RPc p = τ.character (intersectionEquiv H N
      (projection P (H.subgroupOf N) U hLP hUP hdis hfactor p)) := by
  rw [coordinateScalarExtension_character]
  change ((InvariantLowerCyclotomicModelR13.normal (N.subgroupOf H) τ hinv hB).character
    (intersectionEquiv H N (projection P (H.subgroupOf N) U hLP hUP hdis hfactor p)) : ℂ) = _
  exact InvariantLowerCyclotomicModelR13.normal_character (N.subgroupOf H) τ hinv hB _

theorem mapped_coind_character :
    (Representation.coind P.subtype RPc).character = chiInd := by
  rw [coind_character_eq_inducedCharacterFunction]
  congr 1
  funext p
  exact mapped_inflated_character H N τ hinv hB P U hLP hUP hdis hfactor p

theorem tensor_coind_character :
    (IntegralReduction.baseChange (k := ℂ) (Representation.coind P.subtype RP)).character =
      chiInd :=
  (Representation.char_iso (CoinducedRadicalBaseChangeR13.representationEquiv P.subtype RP)).trans
    (mapped_coind_character H N τ hinv hB P U hLP hUP hdis hfactor)

theorem mapped_coind_irreducible (χ : Irr N) (hχ : (χ : N → ℂ) = chiInd) :
    Representation.IsIrreducible (Representation.coind P.subtype RPc) := by
  apply CharacterFieldMultiplicityR12.irreducible_of_irr_character χ
  exact (mapped_coind_character H N τ hinv hB P U hLP hUP hdis hfactor).trans hχ.symm

end Feit.OriginalParabolicCoefficientCharacterR13
