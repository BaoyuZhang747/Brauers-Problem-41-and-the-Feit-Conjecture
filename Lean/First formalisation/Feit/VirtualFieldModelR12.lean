import Feit.VirtualFieldExtensionR12
import Feit.RepresentationHomBaseChangeR2

/-! `cla:virtual-field-model` for the actual supplied finite-dimensional
modules. Multiplicities are computed from their genuine tensor scalar
extensions. Choosing bases is internal, and the original signed family
is preserved. The theorem applies in particular to every number field
embedded in C containing the character field. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.VirtualFieldModelR12
open Representation RepresentationHomBaseChangeR2

variable {A J : Type} [Group A] [Fintype A] [Fintype J]
  (N : Subgroup A) [N.Normal] (k : IntermediateField ℚ ℂ)
  (ρ : Irr N) (hρ : ρ.field ≤ k)
  (W : J → Type) [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
  [∀ j, FiniteDimensional k (W j)]
  (V : ∀ j, Representation k A (W j)) (a : J → ℤ)

include hρ in
theorem exists_extension
    (hinv : ∀ g : A, ∀ x : N, ρ (conjugationAction N g x) = ρ x)
    (hvirtual : ∑ j, (a j : ℂ) * characterInnerProduct (ρ : N → ℂ)
      (IntegralReduction.baseChange (k := ℂ) ((V j).comp N.subtype)).character = 1) :
    ∃ (n : ℕ) (T : Representation k A (Fin n → k)),
      IsIrreducible T ∧ IsIrreducible (coordinateScalarExtension k.subtype T) ∧
      ∀ x : N, (coordinateScalarExtension k.subtype T).character (x : A) = ρ x := by
  classical
  have hc (j : J) :
      (coordinateScalarExtension k.subtype ((coordinates (V j)).comp N.subtype)).character =
        (IntegralReduction.baseChange (k := ℂ) ((V j).comp N.subtype)).character := by
    change (coordinateScalarExtension (algebraMap k ℂ)
      (coordinates ((V j).comp N.subtype))).character = _
    exact (Representation.char_iso
      (baseChangeCoordinateEquiv ℂ ((V j).comp N.subtype))).symm
  apply VirtualFieldExtensionR12.exists_extension N k ρ hρ
    (fun j => Module.finrank k (W j)) (fun j => coordinates (V j)) a hinv
  simpa only [hc] using hvirtual

end Feit.VirtualFieldModelR12
