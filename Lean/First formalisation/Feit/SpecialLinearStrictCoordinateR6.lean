import Feit.SpecialLinearTriangularProjectionSchemeR6
import Feit.SpecialLinearStrictEntriesR6

/-! The literal identity-fiber ideal of the actual diagonal projection.
Its quotient represents exactly the strict kernel on every base algebra;
projection compatibility and the value at the identity are derived from the
already constructed group-scheme maps. -/

noncomputable section
open CategoryTheory Opposite Bialgebra
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictCoordinateR6
open SpecialLinearWeightedTriangularR6 SpecialLinearStrictEntriesR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

abbrev ParabolicRing := SpecialLinearTriangularCoordinateR6.SpecialRing K I w
abbrev DiagonalRing := SpecialLinearCentralizerCoordinateR6.SpecialRing K I w

local instance parabolicCommRing : CommRing (ParabolicRing K I w) := inferInstance
local instance parabolicAlgebra : Algebra K (ParabolicRing K I w) := inferInstance
local instance diagonalCommRing : CommRing (DiagonalRing K I w) := inferInstance
local instance diagonalAlgebra : Algebra K (DiagonalRing K I w) := inferInstance

def projectionPullback : DiagonalRing K I w →ₐ[K] ParabolicRing K I w :=
  (SpecialLinearTriangularProjectionSchemeR6.projectionCoordinateGroup K I w).hom.hom.unop.hom

def identityPullback : DiagonalRing K I w →ₐ[K] K := counitAlgHom K (DiagonalRing K I w)

def identityFiberIdeal : Ideal (ParabolicRing K I w) :=
  Ideal.span (Set.range (fun a : DiagonalRing K I w =>
    projectionPullback K I w a-(Algebra.ofId K (ParabolicRing K I w)) (identityPullback K I w a)))

abbrev KernelRing := ParabolicRing K I w ⧸ identityFiberIdeal K I w

def kernelQuotient : ParabolicRing K I w →ₐ[K] KernelRing K I w :=
  Ideal.Quotient.mkₐ K (identityFiberIdeal K I w)

theorem quotient_projection (a : DiagonalRing K I w) :
    kernelQuotient K I w (projectionPullback K I w a)=
      algebraMap K (KernelRing K I w) (identityPullback K I w a) := by
  have h : kernelQuotient K I w (projectionPullback K I w a-
      (Algebra.ofId K (ParabolicRing K I w)) (identityPullback K I w a))=0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.subset_span
    exact ⟨a,rfl⟩
  simpa only [map_sub,Algebra.ofId_apply,AlgHom.commutes,sub_eq_zero] using h

variable {A : Type u} [CommRing A] [Algebra K A]

set_option maxHeartbeats 800000 in
theorem projection_coordinates (f : ParabolicRing K I w →ₐ[K] A) :
    SpecialLinearCentralizerCoordinateR6.toSpecial K I w (f.comp (projectionPullback K I w))=
      projection I w A (SpecialLinearTriangularCoordinateR6.toSpecial K I w f) :=
  SpecialLinearTriangularProjectionSchemeR6.projectionCoordinate_point K I w
    (CommAlgCat.of K A) (CommAlgCat.ofHom f).op

theorem identity_coordinates :
    SpecialLinearCentralizerCoordinateR6.toSpecial K I w
      ((Algebra.ofId K A).comp (identityPullback K I w))=1 := by
  rw [SpecialLinearCentralizerCoordinateR6.toSpecial_comp]
  change SpecialLinearWeightBlocksR6.specialMap I w (Algebra.ofId K A).toRingHom
    (SpecialLinearCentralizerCoordinateR6.toSpecial K I w
      (counitAlgHom K (DiagonalRing K I w)))=1
  rw [SpecialLinearCentralizerHopfR6.counit_eq,
    SpecialLinearCentralizerCoordinateR6.toSpecial_fromSpecial,map_one]

def toKernel (f : KernelRing K I w →ₐ[K] A) : strictKernel I w A :=
  ⟨SpecialLinearTriangularCoordinateR6.toSpecial K I w (f.comp (kernelQuotient K I w)),by
    change projection I w A (SpecialLinearTriangularCoordinateR6.toSpecial K I w
      (f.comp (kernelQuotient K I w)))=1
    rw [← projection_coordinates]
    have he : (f.comp (kernelQuotient K I w)).comp (projectionPullback K I w)=
        (Algebra.ofId K A).comp (identityPullback K I w) := by
      ext a
      simp only [AlgHom.comp_apply,quotient_projection,AlgHom.commutes,Algebra.ofId_apply]
    rw [he]
    exact identity_coordinates K I w⟩

theorem kernel_projection_coordinates (g : strictKernel I w A) :
    (SpecialLinearTriangularCoordinateR6.fromSpecial K I w g.val).comp (projectionPullback K I w)=
      (Algebra.ofId K A).comp (identityPullback K I w) := by
  apply (SpecialLinearCentralizerCoordinateR6.coordinateEquiv K I w).injective
  change SpecialLinearCentralizerCoordinateR6.toSpecial K I w _=
    SpecialLinearCentralizerCoordinateR6.toSpecial K I w _
  rw [projection_coordinates,SpecialLinearTriangularCoordinateR6.toSpecial_fromSpecial,
    identity_coordinates]
  exact g.property

theorem identityFiberIdeal_le_ker (g : strictKernel I w A) :
    identityFiberIdeal K I w ≤ RingHom.ker
      (SpecialLinearTriangularCoordinateR6.fromSpecial K I w g.val).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨a,rfl⟩
  change SpecialLinearTriangularCoordinateR6.fromSpecial K I w g.val
    (projectionPullback K I w a-(Algebra.ofId K (ParabolicRing K I w))
      (identityPullback K I w a))=0
  rw [map_sub,Algebra.ofId_apply,AlgHom.commutes,sub_eq_zero]
  exact AlgHom.congr_fun (kernel_projection_coordinates K I w g) a

def fromKernel (g : strictKernel I w A) : KernelRing K I w →ₐ[K] A :=
  Ideal.Quotient.liftₐ (identityFiberIdeal K I w)
    (SpecialLinearTriangularCoordinateR6.fromSpecial K I w g.val)
    (fun _ ha => identityFiberIdeal_le_ker K I w g ha)

theorem fromKernel_comp (g : strictKernel I w A) :
    (fromKernel K I w g).comp (kernelQuotient K I w)=
      SpecialLinearTriangularCoordinateR6.fromSpecial K I w g.val :=
  Ideal.Quotient.liftₐ_comp _ _ _

theorem toKernel_entry (f : KernelRing K I w →ₐ[K] A) (i j : I) :
    (toKernel K I w f).val.val.val i j=f (kernelQuotient K I w
      (SpecialLinearTriangularCoordinateR6.specialQuotient K I w
        (GeneralLinearTriangularCoordinateR6.quotientMap K I w
          (GeneralLinearCoordinateAlgebraR6.entry K I i j)))) :=
  SpecialLinearTriangularCoordinateR6.toSpecial_entry K I w (f.comp (kernelQuotient K I w)) i j

theorem fromKernel_entry (g : strictKernel I w A) (i j : I) :
    fromKernel K I w g (kernelQuotient K I w
      (SpecialLinearTriangularCoordinateR6.specialQuotient K I w
        (GeneralLinearTriangularCoordinateR6.quotientMap K I w
          (GeneralLinearCoordinateAlgebraR6.entry K I i j))))=g.val.val.val i j := by
  have h := AlgHom.congr_fun (fromKernel_comp K I w g)
    (SpecialLinearTriangularCoordinateR6.specialQuotient K I w
      (GeneralLinearTriangularCoordinateR6.quotientMap K I w
        (GeneralLinearCoordinateAlgebraR6.entry K I i j)))
  exact h.trans (SpecialLinearTriangularCoordinateR6.fromSpecial_entry K I w g.val i j)

theorem toKernel_fromKernel (g : strictKernel I w A) : toKernel K I w (fromKernel K I w g)=g := by
  apply Subtype.ext
  change SpecialLinearTriangularCoordinateR6.toSpecial K I w
    ((fromKernel K I w g).comp (kernelQuotient K I w))=g.val
  rw [fromKernel_comp,SpecialLinearTriangularCoordinateR6.toSpecial_fromSpecial]

theorem fromKernel_toKernel (f : KernelRing K I w →ₐ[K] A) : fromKernel K I w (toKernel K I w f)=f := by
  apply Ideal.Quotient.algHom_ext
  change (fromKernel K I w (toKernel K I w f)).comp (kernelQuotient K I w)=
    f.comp (kernelQuotient K I w)
  rw [fromKernel_comp]
  exact SpecialLinearTriangularCoordinateR6.fromSpecial_toSpecial K I w _

def coordinateEquiv : (KernelRing K I w →ₐ[K] A) ≃ strictKernel I w A where
  toFun := toKernel K I w
  invFun := fromKernel K I w
  left_inv := fromKernel_toKernel K I w
  right_inv := toKernel_fromKernel K I w

variable {B : Type u} [CommRing B] [Algebra K B]

theorem toKernel_comp (f : KernelRing K I w →ₐ[K] A) (g : A →ₐ[K] B) :
    toKernel K I w (g.comp f)=kernelMap I w g.toRingHom (toKernel K I w f) := by
  apply Subtype.ext
  exact SpecialLinearTriangularCoordinateR6.toSpecial_comp K I w
    (f.comp (kernelQuotient K I w)) g

end Feit.SpecialLinearStrictCoordinateR6
