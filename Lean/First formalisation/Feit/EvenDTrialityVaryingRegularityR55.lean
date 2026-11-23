import Feit.ImportedAlgebraicGeometryMorphismsSeparatedR12
import Feit.EvenDTrialityVaryingQuotientsR55
import Feit.HomogeneousLangFiniteTypeR8

/-! Construct the six locus-regularity fields on the SAME actual quotient
choices. Finite type and quasicompactness come from the quotient source;
separatedness descends from that source to its orbit map and is preserved by
base change and composition. No locally closed orbit assertion is needed for
these six regularity facts. Identifying the reduced DL schemes and their
ordinary/radical/BDR comparisons remains an INTERNAL model obligation. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDTrialityVaryingRegularityR55
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousLangFiberR8
open HomogeneousQuotientSkewOrbitR8 EvenDTrialityVaryingImagesR55
open EvenDTrialityVaryingQuotientsR55
local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

private theorem locus_closedDiagonal_of_source (k : Type) [Field k]
    {G H J : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G} {j : J ⟶ G}
    (Q : QuotientData k G H i) (R : QuotientData k G J j)
    (F : G ⟶ G) (s : H ⟶ J) (hs : i ≫ F = s ≫ j)
    {Z : Over (Spec (CommRingCat.of k))}
    (orbit : Z ⟶ Q.quotient ⨯ R.quotient)
    (hZ : IsClosedImmersion (pullback.diagonal Z.hom)) :
    IsClosedImmersion (pullback.diagonal (locus k Q R F s hs orbit).hom) := by
  haveI : IsSeparated (orbit.left ≫ (Q.quotient ⨯ R.quotient).hom) := by
    rw [orbit.w]
    exact ⟨hZ⟩
  haveI : IsSeparated orbit.left :=
    IsSeparated.of_comp orbit.left (Q.quotient ⨯ R.quotient).hom
  haveI : IsSeparated Q.quotient.hom := ⟨Q.quotient_closedDiagonal⟩
  change IsClosedImmersion (pullback.diagonal
    (pullback.snd orbit.left (graphMap k Q R F s hs).left ≫ Q.quotient.hom))
  infer_instance

variable {k : Type} [Field k]

/-- All six regularity predicates are proved on the retained exact choices. -/
def locusInput (D : Data k) (r : ℕ) (F : End D.G)
    (hpower : D.psi ^ (r+1) = F)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k) :
    LocusInput D r F hpower hQuotient where
  hProduct := hProduct
  hXft := by
    apply HomogeneousLangFiniteTypeR8.locus_locallyOfFiniteType k
    exact (quotientP D r hQuotient).quotient_locallyOfFiniteType
  hXqc := by
    apply HomogeneousLangFiniteTypeR8.locus_quasiCompact k
    exact (quotientP D r hQuotient).quotient_quasiCompact
  hXd := by
    apply locus_closedDiagonal_of_source k
    exact (quotientP D r hQuotient).quotient_closedDiagonal
  hYft := by
    apply HomogeneousLangFiniteTypeR8.locus_locallyOfFiniteType k
    exact (factorQuotient k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J
      (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j
      (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed
      D.hft D.hqc D.haff hQuotient 0).quotient_locallyOfFiniteType
  hYqc := by
    apply HomogeneousLangFiniteTypeR8.locus_quasiCompact k
    exact (factorQuotient k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J
      (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j
      (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed
      D.hft D.hqc D.haff hQuotient 0).quotient_quasiCompact
  hYd := by
    apply locus_closedDiagonal_of_source k
    exact (factorQuotient k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J
      (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j
      (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed
      D.hft D.hqc D.haff hQuotient 0).quotient_closedDiagonal

/-- The original varying-operator geometry is constructed from the registered
quotient/product clauses and the same original positive-image data. -/
def originalGeometry (D : Data k) (r : ℕ) (F : End D.G)
    (hpower : D.psi ^ (r+1) = F)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k) :
    EvenDOriginalVaryingOperatorR55.VaryingGeometry D r F hpower :=
  EvenDTrialityVaryingQuotientsR55.toGeometry
    (locusInput D r F hpower hQuotient hProduct)

end Feit.EvenDTrialityVaryingRegularityR55
