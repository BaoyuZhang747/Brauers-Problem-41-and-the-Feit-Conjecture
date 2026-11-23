import Feit.F4EqualVirtualProjectorR35
import Feit.SkewLeviCompactSupportR8

/-! The literal alternating virtual character of the same fixed compact-support
construction and actual finite scheme action. The original F4 action and trace
comparison are separate application obligations; no virtuality or integrality
of a freely supplied character is assumed. -/
noncomputable section
namespace Feit.F4EqualCohomologyR35
open ClassicalCompactSupportInterfaceR8

variable {k : Type} [Field k] {p : ℕ}
  (C : PublishedCompactSupport k p) (X : Geometry k) (ell : CoefficientPrime p)
  {H : Type} [Group H] [Finite H]
  (action : H →* CategoryTheory.Aut X.obj)

/-- The same designated degreewise cohomology, with its actual inverse pullback action. -/
def omega : VirtualCharacter H :=
  FiniteAlternatingCharacterR8.virtualCharacter (C.dimension X ell)
    (representation C X ell action) (C.lastDegree X ell)

theorem omega_values (h : H) :
    VirtualCharacter.character (omega C X ell action) h = eulerTrace C X ell action h :=
  FiniteAlternatingCharacterR8.character_values (C.dimension X ell)
    (representation C X ell action) (C.lastDegree X ell) h

theorem omega_integer [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hInt : IntegerTraceInput C) (h : H) :
    ∃ z : ℤ, VirtualCharacter.character (omega C X ell action) h = (z : ℂ) := by
  rw [omega_values]
  exact hInt inferInstance hp inferInstance X ell H action h

/-- Fixedness of the projected total cohomology follows from the published
integer Euler trace and the field of the same torus character. -/
theorem projected_galois_fixed [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hInt : IntegerTraceInput C) {B : Type} [Group B] [Finite B]
    (T : Subgroup H) (eta : Irr T)
    (j : B →* IsotypicStabilizerTraceR2.stabilizer T eta)
    (K : IntermediateField ℚ ℂ) (heta : eta.field ≤ K)
    (hB : BrauerRealisationInput B)
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : FixesFieldInCyclotomicClosure K tau) :
    VirtualCharacter.galois hB tau
        (F4EqualVirtualProjectorR35.projected T eta j (omega C X ell action)) =
      F4EqualVirtualProjectorR35.projected T eta j (omega C X ell action) :=
  F4EqualVirtualProjectorR35.galois_fixed T eta j (omega C X ell action)
    (omega_integer C X ell action hp hInt) K heta hB tau hfix

end Feit.F4EqualCohomologyR35
