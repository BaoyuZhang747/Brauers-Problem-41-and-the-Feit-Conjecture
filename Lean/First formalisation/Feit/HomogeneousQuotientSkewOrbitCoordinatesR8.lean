import Feit.HomogeneousQuotientSkewOrbitR8
import Feit.HomogeneousQuotientIntersectionProductOrbitR8

/-! The actual full-intersection product orbit becomes the initial orbit
and diagonal tail under the constructed quotient coordinate isomorphisms.
All maps here come from the original subgroup inclusions. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientSkewOrbitCoordinatesR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientIntersectionMapR8
open HomogeneousQuotientSkewWordR8 HomogeneousQuotientSkewOrbitR8
open HomogeneousQuotientIntersectionProductOrbitR8
variable (k : Type) [Field k] (r : ℕ)
variable (G : Grp (Over (Spec (CommRingCat.of k))))
variable (H : Fin (r+1) → Grp (Over (Spec (CommRingCat.of k))))
variable (J0 : Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀d,H d ⟶ G) (j0 : J0 ⟶ G)
variable (hi : ∀d,IsClosedImmersion (i d).hom.hom.left)
variable (hj0 : IsClosedImmersion j0.hom.hom.left)
variable (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
variable (haff : IsAffine G.X.left)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
variable (Q : ∀d,QuotientData k G (H d) (i d))
variable (R0 : QuotientData k G J0 j0)
local notation "Tq" => factorQuotient k r G H J0 i j0 hi hj0 hft hqc haff hQuotient
local notation "Rq" => targetQuotient k r G H J0 i j0 Q R0
local notation "Xi" => (fun d=>QuotientData.quotient (Q d))

def initialOrbit : (Tq 0).quotient ⟶ (Q 0).quotient ⨯ R0.quotient :=
  orbit k (i 0) j0 (Q 0) R0 (Tq 0)

theorem coordinate_orbit :
    coordinateOrbit k (Fin (r+1)) (fun _=>G) H (targetGroup k r H J0)
      i (targetInclusion k r G H J0 i j0) Q Rq Tq ≫
        prod.map (𝟙 _) (targetSplit k r G H J0 i j0 Q R0).hom =
      (splitIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q).hom ≫
        SkewQuotientCoordinateDiagramR8.productOrbit r Xi
          (initialOrbit k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0) := by
  apply prod.hom_ext
  · apply Pi.hom_ext
    intro d
    refine Fin.cases ?_ (fun a=>?_) d
    · simp only [Category.assoc,prod.map_fst_assoc,coordinateOrbit,prod.lift_fst_assoc,
        Pi.lift_π,Category.id_comp,SkewQuotientCoordinateDiagramR8.productOrbit,
        FiniteProductCoordinatesR8.splitIso,FiniteProductCoordinatesR8.splitInv,
        Pi.lift_π_assoc,Fin.cases_zero,prod.lift_fst,splitIso_first,initialOrbit,orbit]
      rw [←Category.assoc,splitIso_first]
      rfl
    · simp only [Category.assoc,prod.map_fst_assoc,coordinateOrbit,prod.lift_fst_assoc,
        Pi.lift_π,Category.id_comp,SkewQuotientCoordinateDiagramR8.productOrbit,
        FiniteProductCoordinatesR8.splitIso,FiniteProductCoordinatesR8.splitInv,
        Pi.lift_π_assoc,Fin.cases_succ,prod.lift_snd_assoc,splitIso_tail,tail_first]
  · apply prod.hom_ext
    · simp only [Category.assoc,prod.map_snd_assoc,targetSplit,
        FiniteProductCoordinatesR8.splitIso_first,coordinateOrbit,prod.lift_snd_assoc,
        Pi.lift_π,SkewQuotientCoordinateDiagramR8.productOrbit,prod.lift_fst,
        prod.lift_snd,splitIso_first,initialOrbit,orbit]
      change _ ≫ ((FiniteProductCoordinatesR8.splitIso r
        (fun d=>(Rq d).quotient)).hom ≫ prod.fst)=_
      rw [FiniteProductCoordinatesR8.splitIso_first,Pi.lift_π,←Category.assoc,splitIso_first]
      rfl
    · apply Pi.hom_ext
      intro d
      simp only [Category.assoc,prod.map_snd_assoc,targetSplit,
        FiniteProductCoordinatesR8.splitIso_tail,coordinateOrbit,prod.lift_snd_assoc,
        Pi.lift_π,SkewQuotientCoordinateDiagramR8.productOrbit,prod.lift_snd,
        splitIso_tail,tail_second]
      change _ ≫ ((FiniteProductCoordinatesR8.splitIso r
        (fun d=>(Rq d).quotient)).hom ≫ prod.snd ≫
          Pi.π (fun t : Fin r=>(Rq t.succ).quotient) d)=_
      rw [FiniteProductCoordinatesR8.splitIso_tail,Pi.lift_π]
      change Pi.π (fun d=>(Tq d).quotient) d.succ ≫
        second k (i d.succ) (targetInclusion k r G H J0 i j0 d.succ)
          (Q d.succ) (Tq d.succ) = _
      rw [tail_second k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q d]

end Feit.HomogeneousQuotientSkewOrbitCoordinatesR8
