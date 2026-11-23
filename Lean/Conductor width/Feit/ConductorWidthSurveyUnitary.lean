import Feit.ConductorWidthMain
import Feit.ConductorWidthSurvey
import Feit.ConductorWidthUnitaryRootConsequences

/-! The original primitive examples are nonsolvable and 2-rational.
Nonempty index is needed only for nonsolvability; no empty construction
is claimed to contain a nonabelian simple factor. -/

noncomputable section
namespace Feit.ConductorWidthUnitary
open ConductorWidth ConductorWidth.CodeProduct
open scoped BigOperators

theorem codeSubgroup_not_solvable {t : ℕ} (ht : 0 < t) (p : Fin t → ℕ)
    [∀ i, Fact (p i).Prime] (hp : ∀ i, Admissible (p i))
    (B : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    ¬ Group.IsSolvable
      (codeSubgroup (fun i => Outer (p i)) (fun i => parity (p i)) B) := by
  intro hsol
  letI := hsol
  let A := fun i : Fin t => Outer (p i)
  let π := fun i : Fin t => parity (p i)
  let i : Fin t := ⟨0, ht⟩
  letI : Group.IsSolvable (∀ i, (π i).ker) :=
    Group.isSolvable_of_isSolvable_injective (f := normalMap A π B)
      (normalMap_injective A π B)
  letI : Group.IsSolvable ((parity (p i)).ker) :=
    Group.isSolvable_of_surjective (f := Pi.evalMonoidHom (fun j => (π j).ker) i)
      (Function.surjective_eval i)
  letI : Group.IsSolvable (SU3 (p i)) :=
    Group.isSolvable_of_surjective (f := (baseEquiv (p i)).symm.toMonoidHom)
      (baseEquiv (p i)).symm.surjective
  letI := specialUnitary_simple (p i) (hp i)
  letI := specialUnitary_perfect (p i) (hp i)
  exact Group.IsPerfect.not_isSolvable (SU3 (p i)) inferInstance

theorem primitiveCodeCharacter_odd_conductor {t : ℕ} (p : Fin t → ℕ)
    [∀ i, Fact (p i).Prime] (hp : ∀ i, Admissible (p i))
    (hinj : Function.Injective p) (B : Submodule (ZMod 2) (Fin t → ZMod 2))
    (hB : Code.FullSupport B) :
    Odd (characterConductor (primitiveCodeCharacter p hp B).character) := by
  rw [(primitive_code_construction p hp hinj B hB).2.2.1]
  exact prime_product_odd p (fun i => admissible_odd (hp i))

theorem primitiveCodeCharacter_twoRational {t : ℕ} (p : Fin t → ℕ)
    [∀ i, Fact (p i).Prime] (hp : ∀ i, Admissible (p i))
    (hinj : Function.Injective p) (B : Submodule (ZMod 2) (Fin t → ZMod 2))
    (hB : Code.FullSupport B) :
    IsTwoRational (primitiveCodeCharacter p hp B).character :=
  twoRational_of_odd_conductor (primitiveCodeCharacter p hp B)
    (primitiveCodeCharacter_odd_conductor p hp hinj B hB)

end Feit.ConductorWidthUnitary
