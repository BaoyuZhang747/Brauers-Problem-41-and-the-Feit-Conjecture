import Feit.G2PrincipalScalarExtensionR28
import Feit.G2OriginalFixedSixR28
import Feit.MatrixPermutationConjugationR3

/-! DIAGNOSTIC ONLY. Same failed header and unit proof, synchronous elaboration. -/
set_option Elab.async false
noncomputable section
open scoped Classical
namespace Feit.G2OriginalFlagHeaderDiagnosticR28
open Feit.EndomorphismFixedPeriodR11 Feit.MatrixPermutationConjugationR3
open Feit.G2PrincipalHeckeEvaluationR26 Feit.G2PrincipalHeckeSwapR26

variable {Ω : Type*} [Fintype Ω]

def permutationUnits : Equiv.Perm Ω →* (Module.End ℚ (Ω → ℚ))ˣ :=
  (Units.map Matrix.toLinAlgEquiv'.toMonoidHom).comp
    (Matrix.permMatrixHom (R := ℚ) (n := Ω)).toHomUnits

theorem kernel_conjugation (p : Equiv.Perm Ω) (A D : Matrix Ω Ω ℚ)
    (h : ∀ x y, A x y = D (p x) (p y)) :
    (permutationUnits p).val * Matrix.toLinAlgEquiv' A * (permutationUnits p).inv =
      Matrix.toLinAlgEquiv' D := by
  have he : Matrix.reindex p p A = D := by
    ext x y
    change A (p.symm x) (p.symm y) = D x y
    simpa only [Equiv.apply_symm_apply] using h (p.symm x) (p.symm y)
  rw [reindex_eq_conjugation] at he
  simpa only [map_mul] using congrArg (Matrix.toLinAlgEquiv' (R := ℚ)) he

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr
variable [Fintype S] (B : Subgroup S)
local notation "Flags" => S ⧸ B

def normalAction : S →* Equiv.Perm Flags := MulAction.toPermHom S Flags

def normalRepresentation : Representation ℚ S (Flags → ℚ) :=
  (Units.coeHom _).comp (permutationUnits.comp (normalAction sigma f B))

variable (p : Equiv.Perm Flags)
  (hp : ∀ g : S, p (QuotientGroup.mk g) = QuotientGroup.mk (phi g))


#check S
#check B
#check Flags
#check (S ⧸ B)
#synth MulAction S Flags
#check normalAction
#check normalRepresentation
#check p
#check hp

end Feit.G2OriginalFlagHeaderDiagnosticR28
