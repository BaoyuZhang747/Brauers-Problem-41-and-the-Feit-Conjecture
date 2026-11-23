import Feit.CarterCoefficientIntertwinerR15
import Feit.CharacterHom
import Feit.ScalarEndomorphismAbsoluteIrreducibilityR2

/-! Actual invariance of the irreducible Levi character supplies an invertible
coefficient map on the original vector space. The resulting Carter operator
is constructed on the original coinduced carrier. Nonvanishing of the average,
normalization and support-basis realization are separate conclusions. -/
noncomputable section
namespace Feit.CarterCoefficientExistenceR15
open CarterCoefficientIntertwinerR15 ParabolicLeviProjectionR13
open RadicalAverageTranslationR14

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V]
  (L : Subgroup G) (ρ : Representation ℂ L V) [Representation.IsIrreducible ρ]
  (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))

theorem exists_coefficient_unit
    (hchar : ∀ l : L, ρ.character (inverseLeviAction L n hn l) = ρ.character l) :
    ∃ T : (Module.End ℂ V)ˣ, ∀ (l : L) (v : V),
      (T : Module.End ℂ V) (ρ (inverseLeviAction L n hn l) v) =
        ρ l ((T : Module.End ℂ V) v) := by
  letI : FiniteDimensional ℂ V :=
    ScalarEndomorphismAbsoluteIrreducibilityR2.finiteDimensional_of_irreducible ρ
  have hc : ρ.character =
      Representation.character (ρ.comp (inverseLeviAction L n hn).toMonoidHom) := by
    funext l
    exact (hchar l).symm
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    ρ (ρ.comp (inverseLeviAction L n hn).toMonoidHom) hc
  refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e.symm.toLinearEquiv, ?_⟩
  intro l v
  exact LinearMap.congr_fun (e.symm.isIntertwining' l) v

variable (P U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal]

local notation "ρP" => inflate P L U hLP hUP hdis hfactor ρ
local notation "CP" => Representation.coindV P.subtype ρP
local notation "RP" => Representation.coind P.subtype ρP

theorem exists_coefficient_operator
    (hchar : ∀ l : L, ρ.character (inverseLeviAction L n hn l) = ρ.character l) :
    ∃ T : (Module.End ℂ V)ˣ,
      (∀ (l : L) (v : V),
        (T : Module.End ℂ V) (ρ (inverseLeviAction L n hn l) v) =
          ρ l ((T : Module.End ℂ V) v)) ∧
      ∃ F : Representation.IntertwiningMap RP RP, ∀ (f : CP) (x : G),
        (F f).val x = (T : Module.End ℂ V) (theta (K := ℂ) U n f.val x) := by
  obtain ⟨T, hT⟩ := exists_coefficient_unit L ρ n hn hchar
  refine ⟨T, hT,
    coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn
      (T : Module.End ℂ V) hT, ?_⟩
  intro f x
  rfl

end Feit.CarterCoefficientExistenceR15
