import Feit.GeneralReductiveDLSourceR57
import Feit.EvenDTrialityLangFppfRecognitionR56

/-! SAME-object application of the precise general-reductive DL source.
The terminal schematic image and all initial homogeneous quotients are the
already constructed ones. Only the primitive original parabolic/Levi and
finite-field interpretation remains as data. The comparison isomorphism is
constructed from the two universal local-factorization criteria, never an
input. The source clauses require separate explicit registration. Ordinary
trace, radical/series comparison and original family population remain open. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalDLVarietyR57
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open GroupSchemeFixedPointActionR8 GeneralReductiveDLSourceR57
open EvenDTrialityVaryingImagesR55 EvenDTrialityVaryingQuotientsR55
open EvenDTrialityA1CubedQuotientSourceR55 (closedQuotient)
open HomogeneousQuotientSkewOrbitR8 HomogeneousQuotientSkewOrbitCoordinatesR8
open HomogeneousLangFiberR8

local instance overFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of K)))) where
  out _ := inferInstance

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- The original parabolic interpretation on the SAME varying-image data.
No image, quotient, DL variety, comparison or ordinary outcome is a field.
Completeness refers to the already registered quotient constructor. -/
structure ParabolicData (D : Data K) (sigma : End D.G)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement K) where
  P : Grp (Over (Spec (CommRingCat.of K)))
  M : Grp (Over (Spec (CommRingCat.of K)))
  iP : P ⟶ D.G
  iU : D.U ⟶ P
  iM : M ⟶ P
  factor : iU ≫ iP = D.i
  sigmaM : End M
  reductive : Reductive K D.G
  parabolicVariety : ConnectedGroupVariety K P
  leviVariety : ConnectedGroupVariety K M
  closedP : IsClosedImmersion iP.hom.hom.left
  closedM : IsClosedImmersion iM.hom.hom.left
  complete : CompleteQuotient
    (closedQuotient K iP closedP D.hft D.hqc D.haff hQuotient).quotient
  radical : IsUnipotentRadical iU
  leviProduct : D.U.X ⨯ M.X ≅ P.X
  leviProduct_apply : ∀ (T : Over (Spec (CommRingCat.of K)))
    (u : T ⟶ D.U.X) (m : T ⟶ M.X),
    prod.lift u m ≫ leviProduct.hom = (u ≫ iU.hom.hom) * (m ≫ iM.hom.hom)
  positiveFrobenius : FiniteModelSteinbergR11.Domain F K D.G sigma
  stableLevi : sigmaM ≫ iM ≫ iP = iM ≫ iP ≫ sigma
  finiteUpper : Finite (fixedPoints K sigma)
  finiteLower : Finite (fixedPoints K sigmaM)

/-- Construct the source model with the original terminal F(U), its actual
restriction, and its already proved schematic-image ideal equality. -/
def originalModel (D : Data K) (r : ℕ) (sigma : End D.G)
    (hpower : D.psi ^ (r+1) = sigma)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement K)
    (E : ParabolicData (F := F) D sigma hQuotient) : Model F K where
  G := D.G
  P := E.P
  U := D.U
  M := E.M
  J := (image D (r+1)).J
  iP := E.iP
  iU := E.iU
  iM := E.iM
  sigma := sigma
  sigmaM := E.sigmaM
  j := (image D (r+1)).j
  step := (image D (r+1)).step
  reductive := E.reductive
  parabolicVariety := E.parabolicVariety
  leviVariety := E.leviVariety
  closedP := E.closedP
  closedM := E.closedM
  parabolicQuotient := closedQuotient K E.iP E.closedP D.hft D.hqc D.haff hQuotient
  complete := E.complete
  radical := E.radical
  leviProduct := E.leviProduct
  leviProduct_apply := E.leviProduct_apply
  positiveFrobenius := E.positiveFrobenius
  stableLevi := E.stableLevi
  closedImage := (image D (r+1)).closed
  imageFactorization := by
    rw [← Category.assoc, E.factor]
    exact (target_square D (r+1) sigma hpower).symm
  imageIdeal := by
    rw [← Category.assoc, E.factor, ← hpower]
    exact ((image D (r+1)).kernel D.haff).symm
  finiteUpper := E.finiteUpper
  finiteLower := E.finiteLower

private def retypeQuotient
    {G U : Grp (Over (Spec (CommRingCat.of K)))}
    {i j : U ⟶ G} (h : i = j) (Q : QuotientData K G U i) :
    QuotientData K G U j where
  quotient := Q.quotient
  quotient_locallyOfFiniteType := Q.quotient_locallyOfFiniteType
  quotient_quasiCompact := Q.quotient_quasiCompact
  quotient_closedDiagonal := Q.quotient_closedDiagonal
  quotientMap := Q.quotientMap
  quotientMap_surjective := Q.quotientMap_surjective
  quotientMap_stalkFlat := Q.quotientMap_stalkFlat
  action := Q.action
  action_one := Q.action_one
  action_mul := Q.action_mul
  action_quotientMap := Q.action_quotientMap
  right_invariant := by rw [← h]; exact Q.right_invariant
  torsorIso := Q.torsorIso
  torsor_fst := Q.torsor_fst
  torsor_snd := by rw [← h]; exact Q.torsor_snd
  descent := by rw [← h]; exact Q.descent

/-- Retype the SAME quotient and map along the original inclusion equality.
No new choice is made; both projections are definitionally the old ones. -/
def originalQuotient (D : Data K) (r : ℕ) (sigma : End D.G)
    (hpower : D.psi ^ (r+1) = sigma)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement K)
    (E : ParabolicData (F := F) D sigma hQuotient) :
    QuotientData K (originalModel D r sigma hpower hQuotient E).G
      (originalModel D r sigma hpower hQuotient E).U
      ((originalModel D r sigma hpower hQuotient E).iU ≫
        (originalModel D r sigma hpower hQuotient E).iP) :=
  retypeQuotient E.factor.symm (quotientQ D r hQuotient 0)

private theorem mono_over_of_preimmersion {B : Scheme.{0}} {X Y : Over B}
    (f : X ⟶ Y) (hf : IsPreimmersion f.left) : Mono f := by
  letI := hf
  letI : Mono f.left := inferInstance
  constructor
  intro Z a b hab
  apply Over.OverMorphism.ext
  apply (cancel_mono f.left).mp
  exact congrArg (fun g : Z ⟶ Y => g.left) hab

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

variable [IsAlgClosed K] [Algebra.IsAlgebraic F K]

/-- The existing initial Lang locus IS the designated reduced Y_U over its
existing quotient. Both directions are constructed by the two representable
local-factorization criteria and proved inverse by monomorphism cancellation.
The actual original model interpretation remains explicit in E. -/
theorem initial_locus_iso
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (D : Data K) (r : ℕ) (sigma : End D.G) (hpower : D.psi ^ (r+1) = sigma)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement K)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement K)
    (E : ParabolicData (F := F) D sigma hQuotient)
    (S : PublishedSource (F := F) (K := K)) (hSource : ConstructionInput S) :
    let Q := quotientQ D r hQuotient 0
    let R := quotientR0 D r hQuotient
    let O := initialOrbit K r D.G
      (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J
      (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j
      (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed
      D.hft D.hqc D.haff hQuotient (quotientQ D r hQuotient) R
    let M := originalModel D r sigma hpower hQuotient E
    let Qs := originalQuotient D r sigma hpower hQuotient E
    ∃ e : locus K Q R sigma (image D (r+1)).step
        (target_square D (r+1) sigma hpower) O ≅ (S.variety M Qs).obj,
      e.hom ≫ S.projection M Qs =
        toQuotient K Q R sigma (image D (r+1)).step
          (target_square D (r+1) sigma hpower) O := by
  intro Q R O M Qs
  have hred : IsReduced D.G.X.left := E.reductive.1.2.2.2.1
  let q := toQuotient K Q R sigma (image D (r+1)).step
    (target_square D (r+1) sigma hpower) O
  have hNativeMono : Mono q := mono_over_of_preimmersion q
    (LocallyClosedSchemeFactorR8.preimmersion
      (EvenDTrialityInitialOrbitR55.initialLocusFactor D r sigma hpower hQuotient hred hOrbit))
  have hc := hSource inferInstance inferInstance M Qs
  have hPublishedMono : Mono (S.projection M Qs) := mono_over_of_preimmersion _ hc.1
  refine @exists_iso_over (Over (Spec (CommRingCat.of K))) _ _ _ _
    q (S.projection M Qs) hNativeMono hPublishedMono ?_
  intro T x
  have hn := EvenDTrialityLangFppfRecognitionR56.initial_locus_fppf_factorization_iff
    K hBackground hDescent D r sigma hpower hQuotient hred hOrbit T x
  have hs := hc.2.2.1 T x
  apply hn.trans
  constructor
  · rintro ⟨T', c, g, u, v, hcf, hq, hf⟩
    apply hs.mpr
    refine ⟨T', c, g, u, v, hcf, hq, ?_⟩
    have hu : u ≫ (E.iU ≫ E.iP).hom.hom = u ≫ D.i.hom.hom :=
      congrArg (fun z : D.U ⟶ D.G => u ≫ z.hom.hom) E.factor
    exact hf.trans (congrArg
      (fun z => z * (v ≫ (image D (r+1)).j.hom.hom)) hu.symm)
  · intro hy
    obtain ⟨T', c, g, u, v, hcf, hq, hf⟩ := hs.mp hy
    refine ⟨T', c, g, u, v, hcf, hq, ?_⟩
    have hu : u ≫ (E.iU ≫ E.iP).hom.hom = u ≫ D.i.hom.hom :=
      congrArg (fun z : D.U ⟶ D.G => u ≫ z.hom.hom) E.factor
    exact hf.trans (congrArg
      (fun z => z * (v ≫ (image D (r+1)).j.hom.hom)) hu)

end Feit.EvenDOriginalDLVarietyR57
