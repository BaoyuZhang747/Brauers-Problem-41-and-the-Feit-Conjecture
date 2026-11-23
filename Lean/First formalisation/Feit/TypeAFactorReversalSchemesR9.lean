import Feit.TypeAProjectiveFactorReversalR9

/-! The factor reversal is an actual Hopf-algebra and torus-scheme
isomorphism. Only the finite factor permutation is inverted. All arrows
remain forward Frobenius words, and stable-torus recognition is separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical
namespace Feit.TypeAFactorReversalSchemesR9
open CycleFactorReversalR9 TypeADiagonalLatticesR8 TypeAProductTorusR8

variable (r : ℕ)
def reverseAdd (M : Type*) [AddCommGroup M] : (Index r→M)≃+(Index r→M) where
  toFun := reverse r
  invFun := reverse r
  left_inv := reverse_reverse r
  right_inv := reverse_reverse r
  map_add' x y := rfl

variable (K : Type) [Field K]
variable (I : Type) [Fintype I] [DecidableEq I]

def specialCoordinateEquiv :
    SpecialCoordinateRing (Index r) I K≃ₐc[K]SpecialCoordinateRing (Index r) I K :=
  AddMonoidAlgebra.domCongrBialgEquiv K K (reverseAdd r (Character I))

def projectiveCoordinateEquiv :
    ProjectiveCoordinateRing (Index r) I K≃ₐc[K]ProjectiveCoordinateRing (Index r) I K :=
  AddMonoidAlgebra.domCongrBialgEquiv K K (reverseAdd r (Cocharacter I))

theorem special_monomial (x : Index r→Character I) (a : K) :
    specialCoordinateEquiv r K I (AddMonoidAlgebra.single x a)=
      AddMonoidAlgebra.single (reverse r x) a := by
  change AddMonoidAlgebra.domCongr K K (reverseAdd r (Character I))
    (AddMonoidAlgebra.single x a)=_
  rw [AddMonoidAlgebra.domCongr_single]
  rfl

theorem projective_monomial (x : Index r→Cocharacter I) (a : K) :
    projectiveCoordinateEquiv r K I (AddMonoidAlgebra.single x a)=
      AddMonoidAlgebra.single (reverse r x) a := by
  change AddMonoidAlgebra.domCongr K K (reverseAdd r (Cocharacter I))
    (AddMonoidAlgebra.single x a)=_
  rw [AddMonoidAlgebra.domCongr_single]
  rfl

/-- Genuine determinant-one torus group-scheme factor reversal. -/
def specialIso : specialTorus K (Index r) I≅specialTorus K (Index r) I :=
  (hopfSpec (CommRingCat.of K)).mapIso (CommHopfAlgCat.isoMk (specialCoordinateEquiv r K I)).op

/-- Genuine projective torus group-scheme factor reversal, with one scalar
quotient per factor. This is not an inverse Frobenius morphism. -/
def projectiveIso : projectiveTorus K (Index r) I≅projectiveTorus K (Index r) I :=
  (hopfSpec (CommRingCat.of K)).mapIso (CommHopfAlgCat.isoMk (projectiveCoordinateEquiv r K I)).op

theorem specialIso_underlying : (specialIso r K I).hom.hom.hom.left=
    Spec.map (CommRingCat.ofHom (specialCoordinateEquiv r K I).toAlgEquiv.toRingHom) := rfl

theorem projectiveIso_underlying : (projectiveIso r K I).hom.hom.hom.left=
    Spec.map (CommRingCat.ofHom (projectiveCoordinateEquiv r K I).toAlgEquiv.toRingHom) := rfl

end Feit.TypeAFactorReversalSchemesR9
