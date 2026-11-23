import Feit.GreenCharacterFormulaInputR3

/-! Canonical actual irreducible characters from the accepted universal
positive-rank Green/Thiem--Vinroot comparison. Their functions are literally
the constructed rational formulas. The explicit comparison hypothesis proves
that those functions are afforded by genuine ordinary irreducible
representations; no comparison inhabitant is supplied here.

Source qualification: the usual unipotent label is the reference's label for
these exact formulas. This module introduces no abstract unipotent predicate,
restriction irreducibility, GGGR multiplicity or manuscript conclusion. -/

noncomputable section
namespace Feit.GreenFormulaCharactersR3
open GreenCharacterFormulaInputR3 FiniteGreenMatrixValuesR3
open PartitionJordanStringsR3 NilpotentJordanBasisInputR3
open CenteredStandardUnitaryGroupR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (hn : 0 < n) (lam : PartitionOf n)

/-- The function is fixed by the literal formula; the general comparison
supplies only its genuine irreducible realization. -/
def linearCharacter : Irr ((Matrix (Fin n) (Fin n) F)ˣ) :=
  ⟨fun g => (linearValueN h hb F L hJordan n lam g : ℂ), by
    obtain ⟨χ, hχ⟩ := hGL F L n hn lam
    exact ⟨χ.realization, χ.realization_character.trans (funext hχ)⟩⟩

@[simp] theorem linearCharacter_apply (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    linearCharacter h hb hJordan hGL F L n hn lam g =
      (linearValueN h hb F L hJordan n lam g : ℂ) := rfl

theorem linearCharacter_unique (χ : Irr ((Matrix (Fin n) (Fin n) F)ˣ))
    (hχ : ∀ g, χ g = (linearValueN h hb F L hJordan n lam g : ℂ)) :
    χ = linearCharacter h hb hJordan hGL F L n hn lam := Irr.ext hχ

include hGL hn in
theorem existsUnique_linearCharacter :
    ∃! χ : Irr ((Matrix (Fin n) (Fin n) F)ˣ),
      ∀ g, χ g = (linearValueN h hb F L hJordan n lam g : ℂ) :=
  ⟨linearCharacter h hb hJordan hGL F L n hn lam,
    linearCharacter_apply h hb hJordan hGL F L n hn lam,
    linearCharacter_unique h hb hJordan hGL F L n hn lam⟩

end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (n : ℕ) (hn : 0 < n) (lam : PartitionOf n)

def unitaryCharacter : Irr (standardGU F K hquad n) :=
  ⟨fun g => (unitaryValue h hb F K L hquad e hJordan n lam g : ℂ), by
    obtain ⟨χ, hχ⟩ := hGU F K L hquad e n hn lam
    exact ⟨χ.realization, χ.realization_character.trans (funext hχ)⟩⟩

@[simp] theorem unitaryCharacter_apply (g : standardGU F K hquad n) :
    unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam g =
      (unitaryValue h hb F K L hquad e hJordan n lam g : ℂ) := rfl

theorem unitaryCharacter_unique (χ : Irr (standardGU F K hquad n))
    (hχ : ∀ g, χ g = (unitaryValue h hb F K L hquad e hJordan n lam g : ℂ)) :
    χ = unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam := Irr.ext hχ

include hGU hn in
theorem existsUnique_unitaryCharacter :
    ∃! χ : Irr (standardGU F K hquad n),
      ∀ g, χ g = (unitaryValue h hb F K L hquad e hJordan n lam g : ℂ) :=
  ⟨unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam,
    unitaryCharacter_apply h hb hJordan hGU F K L hquad e n hn lam,
    unitaryCharacter_unique h hb hJordan hGU F K L hquad e n hn lam⟩

end Unitary
end Feit.GreenFormulaCharactersR3
