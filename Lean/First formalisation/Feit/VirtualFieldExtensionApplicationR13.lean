import Feit.VirtualMultiplicityModelExtensionR12

/-! A named application of the proved model-extension theorem to the actual
intermediate-field coefficient map. The inferred proof type retains both
literal character hypotheses; this does not construct or assume a field model. -/

noncomputable section
namespace Feit.VirtualFieldExtensionApplicationR13

variable {A J : Type} [Group A] [Fintype A] [Fintype J]
  (N : Subgroup A) [N.Normal] (k : IntermediateField ℚ ℂ)
  (n : ℕ) (R : Representation k N (Fin n → k))
  [Representation.IsIrreducible R]
  [Representation.IsIrreducible (coordinateScalarExtension k.subtype R)]
  (d : J → ℕ) (V : ∀ j, Representation k A (Fin (d j) → k)) (a : J → ℤ)

def exists_extension_partial :=
  VirtualMultiplicityModelExtensionR12.exists_extension k.subtype N n R d V a

end Feit.VirtualFieldExtensionApplicationR13
