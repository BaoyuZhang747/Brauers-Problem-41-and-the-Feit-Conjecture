import Feit.SimpleClassAutomorphisms

/-! The literal stable subset of actual simple-module classes, with its
induced group action. A universe lift permits use with dependent families of
representations without replacing classes by an assumed finite family. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

universe u
variable {K G P : Type u} [Field K] [Group G] [Finite G] [Group P]

abbrev SelectedClass (S : Set (Class K G)) := ULift.{u} {c : Class K G // c ∈ S}

instance (S : Set (Class K G)) : Fintype (SelectedClass S) := Fintype.ofFinite _
instance (S : Set (Class K G)) : DecidableEq (SelectedClass S) := Classical.decEq _

def selectedClass {S : Set (Class K G)} (c : SelectedClass S) : Class K G := c.down.val

theorem selectedClass_injective (S : Set (Class K G)) :
    Function.Injective (selectedClass (S := S)) := by
  intro c d h
  apply ULift.ext
  exact Subtype.ext h

abbrev selectedClassAction (a : P →* MulAut G) (S : Set (Class K G))
    (hS : ∀ p c, c ∈ S → automorphism (a p) c ∈ S) : MulAction P (SelectedClass S) where
  smul p c := ⟨⟨automorphism (a p) c.down.val, hS p c.down.val c.down.property⟩⟩
  one_smul c := by
    apply ULift.ext
    apply Subtype.ext
    change automorphism (a 1) c.down.val = c.down.val
    rw [map_one, automorphism_one]
  mul_smul p q c := by
    apply ULift.ext
    apply Subtype.ext
    change automorphism (a (p * q)) c.down.val =
      automorphism (a p) (automorphism (a q) c.down.val)
    rw [map_mul, automorphism_mul]

theorem selectedClass_smul (a : P →* MulAut G) (S : Set (Class K G))
    (hS : ∀ p c, c ∈ S → automorphism (a p) c ∈ S) (p : P) (c : SelectedClass S) :
    letI := selectedClassAction a S hS
    selectedClass (p • c) = automorphism (a p) (selectedClass c) := rfl

end Feit.SimpleRepresentationClasses
