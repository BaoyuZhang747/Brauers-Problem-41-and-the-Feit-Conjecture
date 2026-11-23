import Feit.HomogeneousLangFiberR8
import Feit.HomogeneousQuotientProductGeometryR8
import Feit.ImportedAlgebraicGeometryMorphismsQuasiSeparatedR6

/-! Actual finite-type and separated geometry for the homogeneous Lang
fiber product. The source of the orbit map is a finite-type scheme; the
quotient product is separated. A genuine locally closed orbit factorization
gives separatedness of the locus. No orbit theorem is assumed or applied.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousLangFiniteTypeR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousLangFiberR8
open HomogeneousQuotientProductGeometryR8
universe u
variable (k : Type u) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G} {j : J ⟶ G}
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
variable (F : G ⟶ G) (s : H ⟶ J) (hs : i ≫ F = s ≫ j)
variable {Z : Over (Spec (CommRingCat.of k))} (orbit : Z ⟶ Q.quotient ⨯ R.quotient)

theorem orbit_locallyOfFiniteType (hZ : LocallyOfFiniteType Z.hom) :
    LocallyOfFiniteType orbit.left := by
  haveI : LocallyOfFiniteType (orbit.left ≫ (Q.quotient ⨯ R.quotient).hom) := by
    rw [orbit.w]
    exact hZ
  exact locallyOfFiniteType_of_comp orbit.left (Q.quotient ⨯ R.quotient).hom

theorem orbit_quasiCompact (hZ : QuasiCompact Z.hom) : QuasiCompact orbit.left := by
  haveI := product_closedDiagonal k Q.quotient R.quotient
    Q.quotient_closedDiagonal R.quotient_closedDiagonal
  haveI : QuasiSeparated (Q.quotient ⨯ R.quotient).hom := ⟨inferInstance⟩
  haveI : QuasiCompact (orbit.left ≫ (Q.quotient ⨯ R.quotient).hom) := by
    rw [orbit.w]
    exact hZ
  exact QuasiCompact.of_comp orbit.left (Q.quotient ⨯ R.quotient).hom

theorem locus_locallyOfFiniteType (hZ : LocallyOfFiniteType Z.hom) :
    LocallyOfFiniteType (locus k Q R F s hs orbit).hom := by
  haveI := orbit_locallyOfFiniteType k Q R orbit hZ
  haveI := Q.quotient_locallyOfFiniteType
  change LocallyOfFiniteType
    (pullback.snd orbit.left (graphMap k Q R F s hs).left ≫ Q.quotient.hom)
  infer_instance

theorem locus_quasiCompact (hZ : QuasiCompact Z.hom) :
    QuasiCompact (locus k Q R F s hs orbit).hom := by
  haveI := orbit_quasiCompact k Q R orbit hZ
  haveI := Q.quotient_quasiCompact
  change QuasiCompact
    (pullback.snd orbit.left (graphMap k Q R F s hs).left ≫ Q.quotient.hom)
  infer_instance

theorem orbit_mono (p : LocallyClosedSchemeFactorR8.Factorization orbit.left) :
    Mono orbit.left := by
  haveI := p.closed_immersion
  haveI := p.open_immersion
  rw [← p.factorization]
  infer_instance

theorem locus_closedDiagonal (p : LocallyClosedSchemeFactorR8.Factorization orbit.left) :
    IsClosedImmersion (pullback.diagonal (locus k Q R F s hs orbit).hom) := by
  haveI := orbit_mono k Q R orbit p
  let P : MorphismProperty Scheme.{u} := @IsClosedImmersion
  have hd : P.diagonal orbit.left := by
    change IsClosedImmersion (pullback.diagonal orbit.left)
    infer_instance
  change P.diagonal
    (pullback.snd orbit.left (graphMap k Q R F s hs).left ≫ Q.quotient.hom)
  exact P.diagonal.comp_mem _ _
    (P.diagonal.pullback_snd orbit.left
      (graphMap k Q R F s hs).left hd) Q.quotient_closedDiagonal

end Feit.HomogeneousLangFiniteTypeR8
