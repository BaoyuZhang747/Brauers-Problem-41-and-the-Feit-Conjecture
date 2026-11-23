import Feit.TypeAOrderedStrictRootsR10
import Feit.SpecialLinearStrictAffineR6

/-! WORK ONLY. The represented strict affine scheme has an explicit injective
map from its A-points to the naive matrix quotient GL(A)/center, and its
L-point image is exactly the existing ordered projective strict subgroup.
The naive quotient is not identified with the full PGL scheme functor on
arbitrary algebras. No ambient projective closed immersion, fppf quotient,
reduced-subgroup recognition, source875 or BDR input is asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAStrictProjectivePointPresentationR10
open SpecialLinearWeightedTriangularR6 SpecialLinearStrictPolynomialR8
open SpecialLinearStrictEntriesR6
variable (I A : Type) [Fintype I] [DecidableEq I] [CommRing A] (w : I → ℤ)

/-- The actual SL strict point followed by the actual full-center quotient. -/
def toProjective : strictKernel I w A →* ProjGenLinGroup I A :=
  ProjGenLinGroup.mk.comp (SpecialLinearGroup.toGL.comp (underlying I w A))

theorem toProjective_injective (i₀ : I) :
    Function.Injective (toProjective I A w) := by
  apply (injective_iff_map_eq_one (toProjective I A w)).mpr
  intro g hg
  have hc : SpecialLinearGroup.toGL (underlying I w A g) ∈
      Subgroup.center (GeneralLinearGroup I A) := ProjGenLinGroup.mk_eq_one.mp hg
  rw [GeneralLinearGroup.center_eq_range_scalar] at hc
  rcases hc with ⟨z,hz⟩
  have hd : (z : A)=g.val.val.val i₀ i₀ := by
    simpa [GeneralLinearGroup.coe_scalar,underlying] using
      congrArg (fun a : GeneralLinearGroup I A=>a.val i₀ i₀) hz
  have hz1 : z=1 := Units.ext (hd.trans (by
    simpa using kernel_entry I w A g i₀ i₀ le_rfl))
  apply underlying_injective I w A
  apply SpecialLinearGroup.toGL_injective
  rw [map_one,map_one,←hz,hz1,map_one]

variable (L : Type) [Field L]

theorem range_eq_projectiveStrict :
    (toProjective I L w).range=TypeAOrderedDualRadicalsR10.projectiveStrict I L w := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    exact TypeAOrderedStrictRootsR10.projective_of_strict I L w
      (underlying I w L g) ⟨g,rfl⟩
  · rintro _ ⟨u,hu,rfl⟩
    have hd : u.val.val.det=1 := by
      have he : GeneralLinearGroup.det u.val=1 := by
        rw [←GeneralLinearWeightedTriangularR6.projection_det I w L u,
          show GeneralLinearWeightedTriangularR6.projection I w L u=1 from hu]
        change GeneralLinearGroup.det (1 : GeneralLinearGroup I L)=1
        exact map_one _
      exact congrArg Units.val he
    let g : strictKernel I w L := ofEntries I w L ⟨u.val.val,hd⟩ (by
      intro i j hij
      exact sub_eq_zero.mp (GeneralLinearWeightedTriangularR6.strict_entries I w L
        ⟨u,hu⟩ i j hij))
    refine ⟨g,?_⟩
    change ProjGenLinGroup.mk (SpecialLinearGroup.toGL (underlying I w L g))=
      ProjGenLinGroup.mk u.val
    congr 1
    apply Units.ext
    rfl

variable (K : Type) [CommRing K]

/-- Points of the actual represented affine strict scheme, with a literal
matrix quotient image; this does not posit a PGL scheme functor. -/
def projectivePoint (B : CommAlgCat K)
    (f : (algSpec (CommRingCat.of K)).obj (op B) ⟶
      (SpecialLinearStrictSchemeR6.kernelGroup K I w).X) : ProjGenLinGroup I B :=
  toProjective I B w (SpecialLinearStrictSchemeR6.pointEquiv K I w B f)

theorem projectivePoint_injective (i₀ : I) (B : CommAlgCat K) :
    Function.Injective (projectivePoint I w K B) :=
  (toProjective_injective I B w i₀).comp
    (SpecialLinearStrictSchemeR6.pointEquiv K I w B).injective

theorem fieldPoint_range :
    Set.range (projectivePoint I w L (CommAlgCat.of L L))=
      (TypeAOrderedDualRadicalsR10.projectiveStrict I L w : Set (ProjGenLinGroup I L)) := by
  ext x
  rw [←range_eq_projectiveStrict I w L]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨SpecialLinearStrictSchemeR6.pointEquiv L I w (CommAlgCat.of L L) f,rfl⟩
  · rintro ⟨g,rfl⟩
    refine ⟨(SpecialLinearStrictSchemeR6.pointEquiv L I w (CommAlgCat.of L L)).symm g,?_⟩
    exact congrArg (toProjective I L w)
      (MulEquiv.apply_symm_apply (SpecialLinearStrictSchemeR6.pointEquiv L I w
        (CommAlgCat.of L L)) g)

end Feit.TypeAStrictProjectivePointPresentationR10
