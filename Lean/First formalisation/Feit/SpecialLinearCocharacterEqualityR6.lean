import Feit.SpecialLinearCocharacterSchemeR6

/-! Extensionality of the constructed actual balanced SL cocharacter in its
integer weights. This small transport keeps source-dependent character data
opaque in concrete consumers. No cocharacter equality is assumed. -/

noncomputable section
open scoped BigOperators
namespace Feit.SpecialLinearCocharacterEqualityR6

universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]

theorem cocharacter_eq (w v : I → ℤ) (hw : ∑i,w i=0) (hv : ∑i,v i=0)
    (h : w=v) :
    SpecialLinearCocharacterSchemeR6.cocharacter K I w hw=
      SpecialLinearCocharacterSchemeR6.cocharacter K I v hv := by
  cases h
  rfl

end Feit.SpecialLinearCocharacterEqualityR6
