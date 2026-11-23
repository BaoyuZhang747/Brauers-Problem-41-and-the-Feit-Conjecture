import Feit.EvenDOriginalDLVarietyR57
import Feit.HomogeneousQuotientOrbitR8

/-! Construct the published Y iso for the actual BDR product model and its
SAME Q/R/intersection-P. The full scheme image and inclusion are already in
Model; no canonical-image replacement or new quotient is chosen here.
The registered orbit clause is applied to this P, then the existing generic
fppf recognition and published criterion give the iso over Q. This is the
missing direct model application for constant and varying product loci.
The original model/root/dual interpretation and BDR projected comparison
remain separate; no trace or original radical comparison is assumed. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalBDRLocusR57
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientProductStabilizerR8 HomogeneousQuotientProductGeometryR8
open GeneralReductiveDLSourceR57 HomogeneousLangFiberR8

local instance overFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of K)))) where
  out _ := inferInstance

private def chosenFactor (k : Type) [Field k] [IsAlgClosed k]
    {G H J : Grp (Over (Spec (CommRingCat.of k)))}
    (i : H ⟶ G) (j : J ⟶ G)
    (hi : IsClosedImmersion i.hom.hom.left) (hj : IsClosedImmersion j.hom.hom.left)
    (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
    (haff : IsAffine G.X.left) (hred : IsReduced G.X.left)
    (Q : QuotientData k G H i) (R : QuotientData k G J j)
    (P : QuotientData k G (pullback i j) (pullback.fst i j ≫ i))
    (hOrbit : ReducedOrbitImmersionInputR8.Statement k) :
    LocallyClosedSchemeFactorR8.Factorization
      (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P).left := by
  let pres := Classical.choice (hOrbit inferInstance G
    (GroupSchemeIntersectionR8.group k i j) (GroupSchemeIntersectionR8.inclusion k i j)
    (Q.quotient ⨯ R.quotient) (action k Q R) (identityPair k Q R)
    hft hqc haff hred
    (GroupSchemeIntersectionR8.locallyOfFiniteType k i j hi hj hft)
    (GroupSchemeIntersectionR8.quasiCompact k i j hi hj hqc)
    (GroupSchemeIntersectionR8.inclusion_isClosedImmersion k i j hi hj)
    (product_locallyOfFiniteType k Q.quotient R.quotient
      Q.quotient_locallyOfFiniteType R.quotient_locallyOfFiniteType)
    (product_quasiCompact k Q.quotient R.quotient
      Q.quotient_quasiCompact R.quotient_quasiCompact)
    (product_closedDiagonal k Q.quotient R.quotient
      Q.quotient_closedDiagonal R.quotient_closedDiagonal)
    (fullStabilizer k Q R hi hj) P)
  have he : pres.immersion = HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P := by
    apply HomogeneousQuotientDescentR8.hom_ext k P
    exact pres.quotient_square.trans ((orbitMap_eq k Q R).trans
      (HomogeneousQuotientIntersectionMapR8.orbit_square k i j Q R P).symm)
  exact congrArg (fun f => f.left) he ▸ pres.locallyClosed

private theorem exists_iso_over {C : Type*} [Category C]
    {L Y Q : C} (q : L ⟶ Q) (p : Y ⟶ Q) [Mono q] [Mono p]
    (h : ∀ (T : C) (x : T ⟶ Q),
      (∃! l : T ⟶ L, l ≫ q = x) ↔ (∃! y : T ⟶ Y, y ≫ p = x)) :
    ∃ e : L ≅ Y, e.hom ≫ p = q := by
  have hl : ∃! l : L ⟶ L, l ≫ q = q := by
    refine ⟨𝟙 L, Category.id_comp q, ?_⟩
    intro l he
    apply (cancel_mono q).mp
    simpa only [Category.id_comp] using he
  have hy : ∃! y : Y ⟶ Y, y ≫ p = p := by
    refine ⟨𝟙 Y, Category.id_comp p, ?_⟩
    intro y he
    apply (cancel_mono p).mp
    simpa only [Category.id_comp] using he
  obtain ⟨f,hf,_⟩ := (h L q).mp hl
  obtain ⟨g,hg,_⟩ := (h Y p).mpr hy
  refine ⟨⟨f,g,?_,?_⟩,hf⟩
  · apply (cancel_mono q).mp
    simp only [Category.assoc, hg, hf, Category.id_comp]
  · apply (cancel_mono p).mp
    simp only [Category.assoc, hf, hg, Category.id_comp]

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  [IsAlgClosed K] [Algebra.IsAlgebraic F K]

private theorem radical_closed (D : Model F K) :
    IsClosedImmersion (D.iU ≫ D.iP).hom.hom.left := by
  letI := D.radical.1
  letI := D.closedP
  change IsClosedImmersion (D.iU.hom.hom.left ≫ D.iP.hom.hom.left)
  infer_instance

/-- The SAME model's Lang pullback is the prescribed reduced Y over the
existing quotient. Both directions use actual test schemes and the complete
scheme intersection. The iso and its projection square are conclusions. -/
theorem model_locus_iso
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement K)
    (D : Model F K)
    (Q : QuotientData K D.G D.U (D.iU ≫ D.iP))
    (R : QuotientData K D.G D.J D.j)
    (P : QuotientData K D.G (pullback (D.iU ≫ D.iP) D.j)
      (pullback.fst (D.iU ≫ D.iP) D.j ≫ (D.iU ≫ D.iP)))
    (S : PublishedSource (F := F) (K := K)) (hSource : ConstructionInput S) :
    let O := HomogeneousQuotientIntersectionMapR8.orbit K (D.iU ≫ D.iP) D.j Q R P
    ∃ e : locus K Q R D.sigma D.step D.imageFactorization.symm O ≅ (S.variety D Q).obj,
      e.hom ≫ S.projection D Q =
        toQuotient K Q R D.sigma D.step D.imageFactorization.symm O := by
  intro O
  let q := toQuotient K Q R D.sigma D.step D.imageFactorization.symm O
  have hfactor := HomogeneousLangFiberR8.locallyClosedFactor K Q R
    D.sigma D.step D.imageFactorization.symm O
    (chosenFactor K (D.iU ≫ D.iP) D.j (radical_closed D) D.closedImage
      D.reductive.1.1 D.reductive.1.2.1 D.reductive.1.2.2.1
      D.reductive.1.2.2.2.1 Q R P hOrbit)
  letI : Mono q.left := by
    letI := LocallyClosedSchemeFactorR8.preimmersion hfactor
    infer_instance
  letI : Mono q := Over.mono_of_mono_left q
  have hc := hSource inferInstance inferInstance D Q
  letI : Mono (S.projection D Q).left := by
    letI := hc.1
    infer_instance
  letI : Mono (S.projection D Q) := Over.mono_of_mono_left _
  apply exists_iso_over q (S.projection D Q)
  intro T x
  exact (EvenDTrialityLangFppfRecognitionR56.locus_fppf_factorization_iff
    K (D.iU ≫ D.iP) D.j Q R P D.sigma D.step D.imageFactorization.symm
    hBackground hDescent D.reductive.1.1 T x).trans (hc.2.2.1 T x).symm

end Feit.EvenDOriginalBDRLocusR57
