import Feit.SpecialLinearStrictSchemeR6
import Feit.GeneralLinearSchemeIntegralR6

/-! The SAME identity-fiber coordinate quotient is a polynomial ring in the
positive-weight entries. Hence the actual strict-kernel scheme is an affine
space, with its original matrix-entry formulas, and is integral/connected over
an integral-domain base. No abstract unipotent-radical maximality is asserted. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictAffineR6
open SpecialLinearStrictCoordinateR6 SpecialLinearStrictEntriesR6
open SpecialLinearWeightedTriangularR6 SpecialLinearStrictSchemeR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

abbrev AffineRing := MvPolynomial (PositiveEntry I w) K

def entryCoordinate (ij : PositiveEntry I w) : KernelRing K I w :=
  SpecialLinearStrictHopfR6.entry K I w ij.val.1 ij.val.2

def toPolynomial : KernelRing K I w →ₐ[K] AffineRing K I w :=
  fromKernel K I w (assemble I w (AffineRing K I w) (fun ij => MvPolynomial.X ij))

def fromPolynomial : AffineRing K I w →ₐ[K] KernelRing K I w :=
  MvPolynomial.aeval (entryCoordinate K I w)

theorem fromPolynomial_X (ij : PositiveEntry I w) :
    fromPolynomial K I w (MvPolynomial.X ij)=entryCoordinate K I w ij :=
  MvPolynomial.aeval_X _ _

theorem toPolynomial_entry (ij : PositiveEntry I w) :
    toPolynomial K I w (entryCoordinate K I w ij)=MvPolynomial.X ij := by
  rw [toPolynomial,entryCoordinate,SpecialLinearStrictHopfR6.entry,fromKernel_entry]
  exact congrFun (entries_assemble I w (AffineRing K I w) (fun ij => MvPolynomial.X ij)) ij

theorem toPolynomial_fromPolynomial :
    (toPolynomial K I w).comp (fromPolynomial K I w)=AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro ij
  change toPolynomial K I w (fromPolynomial K I w (MvPolynomial.X ij))=MvPolynomial.X ij
  rw [fromPolynomial_X,toPolynomial_entry]

theorem universal_entries : entries I w (KernelRing K I w)
    (toKernel K I w (AlgHom.id K (KernelRing K I w)))=entryCoordinate K I w := by
  funext ij
  exact toKernel_entry K I w (AlgHom.id K _) ij.val.1 ij.val.2

theorem fromPolynomial_toPolynomial :
    (fromPolynomial K I w).comp (toPolynomial K I w)=AlgHom.id K _ := by
  apply (coordinateEquiv K I w).injective
  change toKernel K I w ((fromPolynomial K I w).comp (toPolynomial K I w))=
    toKernel K I w (AlgHom.id K _)
  rw [toPolynomial,toKernel_comp,toKernel_fromKernel,assemble_natural]
  have he : (fun ij : PositiveEntry I w => (fromPolynomial K I w).toRingHom (MvPolynomial.X ij))=
      entryCoordinate K I w := funext (fromPolynomial_X K I w)
  rw [he,← universal_entries]
  exact assemble_entries I w (KernelRing K I w) _

def polynomialEquiv : KernelRing K I w ≃ₐ[K] AffineRing K I w :=
  AlgEquiv.ofAlgHom (toPolynomial K I w) (fromPolynomial K I w)
    (toPolynomial_fromPolynomial K I w) (fromPolynomial_toPolynomial K I w)

abbrev affineSpace : Over (Spec (CommRingCat.of K)) :=
  (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K (AffineRing K I w)))

/-- An isomorphism of the actual underlying schemes, not an additive-group identification. -/
def affineIso : (kernelGroup K I w).X ≅ affineSpace K I w :=
  (algSpec (CommRingCat.of K)).mapIso (CommAlgCat.isoMk (polynomialEquiv K I w).symm).op

theorem affineIso_hom : (affineIso K I w).hom=
    (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom (fromPolynomial K I w)).op := rfl

theorem affineIso_point_entry (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (kernelGroup K I w).X)
    (ij : PositiveEntry I w) :
    ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (affineIso K I w).hom)).unop.hom (MvPolynomial.X ij)=
        (pointEquiv K I w A f).val.val.val ij.val.1 ij.val.2 := by
  rw [affineIso_hom,Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  change coordinatePullback K I w A f (fromPolynomial K I w (MvPolynomial.X ij))=_
  rw [fromPolynomial_X,pointEquiv_entry]
  rfl

instance kernelCoordinateDomain [IsDomain K] : IsDomain (KernelRing K I w) :=
  MulEquiv.isDomain (AffineRing K I w) (polynomialEquiv K I w).toMulEquiv

theorem kernel_isIntegral [IsDomain K] : IsIntegral (kernelGroup K I w).X.left := by
  change IsIntegral (Spec (CommRingCat.of (KernelRing K I w)))
  infer_instance

theorem kernel_irreducible [IsDomain K] : IrreducibleSpace (kernelGroup K I w).X.left := by
  let := kernel_isIntegral K I w
  infer_instance

theorem kernel_connected [IsDomain K] : ConnectedSpace (kernelGroup K I w).X.left := by
  let := kernel_irreducible K I w
  infer_instance

end Feit.SpecialLinearStrictAffineR6
