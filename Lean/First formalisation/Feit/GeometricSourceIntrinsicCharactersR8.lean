import Feit.GeometricSourceLinearTorusEquivR8
import Feit.GeometricSourceUnitaryTorusEquivR8

/-! The original embedded profile character transported to every intrinsic
torus point. This construction is independent of the published DL source.
The separately registered intrinsic evaluation identifies its dual character. -/
noncomputable section
open scoped Classical
namespace Feit.GeometricSourceIntrinsicCharactersR8
open ClassicalBlockRationalDLInterfaceR7 ClassicalToralDualityEvaluationInterfaceR7
open FiniteTorusDualLabelsR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

namespace Linear
open GeometricSourceLinearTorusEquivR8 GeometricSourceLinearTorusPairR7
variable (n : ℕ) (hn : 0<n) (mu : LinearLabels F L n)

def originalCharacter : torusPoints F L (datum F L n hn) false
    (torusPair F L n hn mu) →* ℂˣ :=
  (GeometricSourceLinearTorusR6.character F L n mu).comp
    ((GeometricSourceLinearTorusR6.imageEquiv F L n mu).toMonoidHom.comp
      ((originalTorus F L n mu).subtype.comp (originalEquiv F L n hn mu).symm.toMonoidHom))

@[simp] theorem originalCharacter_apply (x : originalTorus F L n mu) :
    originalCharacter F L n hn mu (originalEquiv F L n hn mu x) =
      GeometricSourceLinearTorusR6.character F L n mu
        (GeometricSourceLinearTorusR6.imageEquiv F L n mu x.val) := by
  change GeometricSourceLinearTorusR6.character F L n mu
    (GeometricSourceLinearTorusR6.imageEquiv F L n mu
      (((originalEquiv F L n hn mu).symm (originalEquiv F L n hn mu x)).val)) = _
  rw [MulEquiv.symm_apply_apply]

theorem originalCharacter_eq (p : ℕ) [Fact p.Prime] [CharP L p]
    (psi : SourceFiniteFieldConventionR5.Convention L p) (U : PublishedSource F L p psi)
    (hEval : ToralDualityEvaluationInput F L p psi U) :
    originalCharacter F L n hn mu = U.dualCharacter (datum F L n hn) false
      (torusPair F L n hn mu) (GeometricSourceLinearTorusPointsR8.dualPoint F L p psi n hn mu) := by
  apply MonoidHom.ext
  intro t
  obtain ⟨x,rfl⟩ := (originalEquiv F L n hn mu).surjective t
  rw [originalCharacter_apply]
  exact (GeometricSourceLinearToralCharacterR8.original_character F L p psi U hEval n hn mu x.val x.property).symm
end Linear

namespace Unitary
open GeometricSourceUnitaryTorusEquivR8 GeometricSourceUnitaryTorusPairR8
variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (n : ℕ) (hn : 0<n) (mu : UnitaryLabels F L n)

def originalCharacter : torusPoints F L (datum F L n hn) false
    (torusPair F L K hquad e hGrove n hn mu) →* ℂˣ :=
  (GeometricSourceUnitaryTorusR6.character F K L hquad e hGrove n mu).comp
    ((GeometricSourceUnitaryTorusR6.imageEquiv F K L hquad e hGrove n mu).toMonoidHom.comp
      ((originalTorus F K L hquad e hGrove n mu).subtype.comp
        (originalEquiv F K L hquad e hGrove n hn mu).symm.toMonoidHom))

@[simp] theorem originalCharacter_apply (x : originalTorus F K L hquad e hGrove n mu) :
    originalCharacter F L K hquad e hGrove n hn mu
        (originalEquiv F K L hquad e hGrove n hn mu x) =
      GeometricSourceUnitaryTorusR6.character F K L hquad e hGrove n mu
        (GeometricSourceUnitaryTorusR6.imageEquiv F K L hquad e hGrove n mu x.val) := by
  change GeometricSourceUnitaryTorusR6.character F K L hquad e hGrove n mu
    (GeometricSourceUnitaryTorusR6.imageEquiv F K L hquad e hGrove n mu
      (((originalEquiv F K L hquad e hGrove n hn mu).symm
        (originalEquiv F K L hquad e hGrove n hn mu x)).val)) = _
  rw [MulEquiv.symm_apply_apply]

theorem originalCharacter_eq (p : ℕ) [Fact p.Prime] [CharP L p]
    (psi : SourceFiniteFieldConventionR5.Convention L p) (U : PublishedSource F L p psi)
    (hEval : ToralDualityEvaluationInput F L p psi U) :
    originalCharacter F L K hquad e hGrove n hn mu = U.dualCharacter (datum F L n hn) false
      (torusPair F L K hquad e hGrove n hn mu)
      (GeometricSourceUnitaryTorusPointsR8.dualPoint F K L hquad e hGrove p psi n hn mu) := by
  apply MonoidHom.ext
  intro t
  obtain ⟨x,rfl⟩ := (originalEquiv F K L hquad e hGrove n hn mu).surjective t
  rw [originalCharacter_apply]
  exact (GeometricSourceUnitaryToralCharacterR8.original_character F K L hquad e hGrove p psi U hEval n hn mu x.val x.property).symm
end Unitary
end Feit.GeometricSourceIntrinsicCharactersR8
