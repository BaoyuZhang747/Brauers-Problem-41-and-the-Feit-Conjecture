import Mathlib.Init
import Feit.TrialityOriginalGeometricConclusionR57
import Feit.TrialityOriginalTerminalFModelR58
import Feit.TrialityOriginalCoprimeOrdinaryR58
import Feit.EvenDOriginalLeviRadicalActionR57
import Feit.FiniteModelSteinbergPowerR11

/-! The original prescribed triality conclusion with its ordinary comparison
constructed on the actual terminal-F parabolic model. R0 is fixed before
selecting sign/theta or the corrected-root witness. The same parabolic and
Levi-product data are reindexed afterward, so the proved Model equality
identifies the published operator. The lower coordinate is d.data.lower.
The final proof applies the accepted geometric conclusion once. Actual
source/series/parabolic applicability and the precise hRadical on its same
private chosenScheme remain explicit. No new Source premise or equality of
induction outcomes is supplied. Parents remain FULL-gated before native. -/
noncomputable section
set_option Elab.async false
set_option stderrAsMessages false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalOrdinaryConclusionR58
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalPairSeedR45 TrialityOriginalFullRealizationR48
open TrialityCoprimeOriginalComplementR45 VirtualFiberProduct CharacterExtensions
open TrialitySelectedThetaCoprimeR56
open ClassicalCompactSupportInterfaceR8
open EvenDOriginalDLVarietyR57 GeneralReductiveDLSourceR57
open TrialityOriginalTerminalFModelR58

/-- Elaborate the unchanged varying construction on abstract preselection data.
Only the later caller substitutes its selected corrected-root witness. -/
private def originalVaryingWithEnd
    {F0 k : Type} [Field F0] [Fintype F0] [Field k] [Algebra F0 k]
    (D0 : EvenDTrialityVaryingImagesR55.Data k) (F : End D0.G)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (E0 : ParabolicData (F := F0) D0 F hQuotient) (psiD : End D0.G)
    [Fintype (fixedPoints k F)]
    (psi : MulAut (fixedPoints k F)) (H : Subgroup (Ambient psi))
    (E : Subgroup (Ambient psi ⧸ normal psi))
    (u : actualUpper (normal psi) E) (huH : (u : Ambient psi) ∈ H)
    (eLower : (normal psi).subgroupOf H ≃* fixedPoints k E0.sigmaM)
    (r : ℕ) (hpower : psiD ^ (r + 1) = F)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
    (cU : fixedPoints k E0.sigmaM → Aut D0.U)
    (hcU : ∀ l, HomogeneousQuotientTranslationsR8.Normalizes k (i := D0.i)
      (EvenDOriginalDLOrdinaryR57.lowerPoint (F := F0) (K := k) D0 F hQuotient E0 l)
      (cU l).hom) :
    TrialityOriginalSkewSourceR50.SkewData k
      (EvenDOriginalAmbientFibreR44.normal (action (normal psi) E u))
      ((EvenDOriginalAmbientFibreR44.normal (action (normal psi) E u)).subgroupOf
        (EvenDOriginalAmbientFibreR44.lower (action (normal psi) E u)
          (actualTorus (normal psi) H E)
          (TrialityCoprimeOriginalLowerR47.lowerAction (normal psi) H E u huH)
          (TrialityCoprimeOriginalLowerR47.lowerAction_val (normal psi) H E u huH))) :=
  set_option backward.isDefEq.respectTransparency true in
  by
    run_tac do
      liftM (m := IO) do
        IO.eprintln "FEIT_ORDINARY_BOUNDARY 00_HELPER_TACTIC_ENTRY"
        (← IO.getStderr).flush
    cases D0 with
    | mk U G i oldPsi hi hft hqc haff hImage =>
      run_tac do
        liftM (m := IO) do
          IO.eprintln "FEIT_ORDINARY_BOUNDARY 10_AFTER_DATA_CASES"
          (← IO.getStderr).flush
      let Ecopy := @TrialityOriginalTerminalFModelR58.parabolicWithEnd
        F0 k ‹Field F0› ‹Fintype F0› ‹Field k› ‹Algebra F0 k›
        ⟨U, G, i, oldPsi, hi, hft, hqc, haff, hImage⟩ F hQuotient E0 psiD
      run_tac do
        liftM (m := IO) do
          IO.eprintln "FEIT_ORDINARY_BOUNDARY 20_AFTER_PARABOLIC_COPY"
          (← IO.getStderr).flush
      let eN := TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv psi E u
      let eL := TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv psi H E u huH eLower
      exact EvenDOriginalDLOperatorR57.varying (F := F0) (K := k)
        ⟨U, G, i, psiD, hi, hft, hqc, haff, hImage⟩ r F hpower hQuotient hProduct
        Ecopy cU hcU eN eL
      run_tac do
        liftM (m := IO) do
          IO.eprintln "FEIT_ORDINARY_BOUNDARY 30_AFTER_FINAL_EXACT"
          (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_ORDINARY_BOUNDARY 40_AFTER_HELPER_COMMAND"
    (← IO.getStderr).flush

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

local instance rawFinite {S : Type} [Group S] [Fintype S]
    (psi : MulAut S) (E : Subgroup (Ambient psi ⧸ normal psi))
    (u : actualUpper (normal psi) E) :
    Finite ((actualNormal (normal psi) E) ⋊[action (normal psi) E u]
      (complement (normal psi) E u)) :=
  Finite.of_equiv ((actualNormal (normal psi) E) × complement (normal psi) E u)
    SemidirectProduct.equivProd.symm


-- This component exclusion affects automated premise indexing only.
-- The public theorem and all explicit applications remain unchanged.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "original_selected_ordinary_coprime"

/-- Fix the published terminal-F operator before selection, and derive the
ordinary comparison for the SAME selected geometric witness. -/
theorem original_selected_ordinary_coprime
(K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k] [Algebra.IsAlgebraic K k]
  (G : Grp (Over (Spec (CommRingCat.of k)))) (sigma F : End G)
  (m : ℕ) (hroot : sigma^m=F)
  (hDomainG : FiniteModelSteinbergR11.Domain K k G sigma)
  [Fintype (fixedPoints k F)]

{X : Type} [MulAction (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) X]
  (D : LeviImages k G (X:=X)) (x : X)
  [Mono (D.inclusion x).hom.hom]
  (representative : Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) → End G)
  (himage : ∀ a y, (D.inclusion (a • y)).hom.hom.left.ker =
    (D.inclusion y ≫ representative a).hom.hom.left.ker)
  (FL : End (D.group x))
  [Finite (fixedPoints k FL)]
  (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
  (hDomainL : FiniteModelSteinbergR11.Domain K k (D.group x) FL)
  (hFL : FL ≫ D.inclusion x=D.inclusion x ≫ F)
  (hcomm : ∀ a, representative a ≫ F=F ≫ representative a)
  (hupper : ∀ a n, (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) a n).val=pointEnd k (representative a) n.val)


{TD : Type} [Group TD] (FD : TD →* TD)
  (series : TD → Set (Irr (fixedPoints k FL)))
  (dualOperator : MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x → TD → TD)
  (hcov : ∀ a t chi, chi∈series t ↔
    Irr.automorphism (E6O7OriginalLowerActionR45.lowerAction
      k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper a)
      chi∈series (dualOperator a t))
  (hrational : ∀ z, FD z=z → ∀ t, series (z*t*z⁻¹)=series t)


(t : TD)


    (y0 : fixedPoints k F) (tauL : End (D.group x))
    (hrep : representative (⟨y0,generatorAut (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩ : Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))=
      innerEnd k G y0.val*sigma)
    (hsquare : tauL ≫ D.inclusion x=D.inclusion x ≫ (innerEnd k G y0.val*sigma))
    (hTauDominant : IsDominant tauL.hom.hom.left)
    (hLeviReduced : IsReduced (D.group x).X.left)
    (z : TD) (hz : FD z=z)
    (hdual : ∀ ha : (⟨y0,generatorAut (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩ : Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))∈MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x,
      dualOperator ⟨⟨y0,generatorAut (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩,ha⟩ t=z*t*z⁻¹)
    (hinner : ∀ b : fixedPoints k FL,
      representative (SemidirectProduct.inl ((fixedMap k (D.inclusion x) FL F hFL) b))=
        innerEnd k G (pointMap k (D.inclusion x) b.val))
    {W Q Qstar : Type} [Group W] [Group Q] [Group Qstar]
    (q : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) (series t)) ⊤ →* Q)
    (hq : q.ker=((fixedMap k (D.inclusion x) FL F hFL)).range.comap
      (E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) (series t)) ⊤).subtype)
    (iDual : W →* TD) (Lstar : Subgroup W)
    (qstar : W →* Qstar) (hqstar : qstar.ker=Lstar)
    (quotientDual : Q →* Qstar) (hfaithful : Function.Injective quotientDual)
    (hcentral : (Subgroup.centralizer ({t} : Set TD)).comap iDual≤Lstar)
    (htransport : ∀ n : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) (series t)) ⊤,
      ∃ d : W, quotientDual (q n)=qstar d ∧ ∃ l : Lstar,
        iDual d*t*(iDual d)⁻¹=iDual l.val*t*(iDual l.val)⁻¹)
    (hpartition : ∀ t u beta, beta∈series t → beta∈series u → series t=series u)
    (U : Grp (Over (Spec (CommRingCat.of k)))) (iU : U ⟶ G)
    (hiU : IsClosedImmersion iU.hom.hom.left)
    (hGft : LocallyOfFiniteType G.X.hom) (hGqc : QuasiCompact G.X.hom)
    (hGaff : IsAffine G.X.left)
    (hAffineImage : EvenDTrialityA1CubedImageSourceR55.AffineImageStatement k)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (P0 : Grp (Over (Spec (CommRingCat.of k))))
    (iP : P0 ⟶ G) (iUP : U ⟶ P0) (iM : D.group x ⟶ P0)
    (hUFactor : iUP ≫ iP = iU)
    (hLeviSquare : iM ≫ iP = D.inclusion x)
    (hReductive : Reductive k G)
    (hParabolicVariety : ConnectedGroupVariety k P0)
    (hLeviVariety : ConnectedGroupVariety k (D.group x))
    (hClosedP : IsClosedImmersion iP.hom.hom.left)
    (hClosedM : IsClosedImmersion iM.hom.hom.left)
    (hComplete : CompleteQuotient
      (EvenDTrialityA1CubedQuotientSourceR55.closedQuotient k iP hClosedP
        hGft hGqc hGaff hQuotient).quotient)
    (hParabolicRadical : IsUnipotentRadical iUP)
    (leviProduct : U.X ⨯ (D.group x).X ≅ P0.X)
    (hLeviProduct : ∀ (T : Over (Spec (CommRingCat.of k)))
      (u : T ⟶ U.X) (l : T ⟶ (D.group x).X),
      prod.lift u l ≫ leviProduct.hom =
        (u ≫ iUP.hom.hom) * (l ≫ iM.hom.hom))
    (Published : PublishedSource (F := K) (K := k))
    (hConstruction : ConstructionInput Published)
    (haorder : orderOf (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)=m) :
    let D0 : EvenDTrialityVaryingImagesR55.Data k := {
      U := U, G := G, i := iU, psi := F, hi := hiU,
      hft := hGft, hqc := hGqc, haff := hGaff, hImage := hAffineImage }
    let E0 : ParabolicData (F := K) D0 F hQuotient := {
      P := P0, M := D.group x, iP := iP, iU := iUP, iM := iM,
      factor := hUFactor, sigmaM := FL,
      reductive := hReductive, parabolicVariety := hParabolicVariety,
      leviVariety := hLeviVariety, closedP := hClosedP, closedM := hClosedM,
      complete := hComplete, radical := hParabolicRadical,
      leviProduct := leviProduct, leviProduct_apply := hLeviProduct,
      positiveFrobenius := by
        have hm : 0 < m := by
          rw [← haorder]
          exact orderOf_pos _
        simpa only [hroot] using
          FiniteModelSteinbergPowerR11.domain_power K k G sigma hDomainG m hm,
      stableLevi := by
        simpa only [← hLeviSquare, Category.assoc] using hFL,
      finiteUpper := inferInstance, finiteLower := inferInstance }
    let R0 := Published.induction (terminalModel D0 F hQuotient E0)
    ∀(dualLevi : Subgroup TD) (semisimple : Set TD)
    (upperSeries : TD → Set (Irr (fixedPoints k F)))
    (hDL : ∀ s ∈ semisimple, FD s = s →
      Subgroup.centralizer ({s} : Set TD) ⊓ SkewFixedPoints.fixedSubgroup FD ≤ dualLevi →
      ∀ xi : Irr (fixedPoints k F), xi ∈ upperSeries s →
      ∃ signBool : Bool, ∃! beta : Irr (fixedPoints k FL), beta ∈ series s ∧
        ∀ n, xi n = ((-1 : cyclotomicClosure)^signBool.toNat * R0 beta.closureValue n : ℂ))
    (hGalois : ∀ s ∈ semisimple, FD s = s →
      ∀ beta : Irr (fixedPoints k FL), beta ∈ series s →
      ∀ (gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) n,
        R0 (fun y => gamma (beta.closureValue y)) n = gamma (R0 beta.closureValue n))
    (ht : t ∈ semisimple) (hFt : FD t = t)
    (connected : Subgroup TD)
    (hconnected : Subgroup.centralizer ({t} : Set TD) = connected)
    (hLevi : connected ≤ dualLevi)
    (chi : Irr (fixedPoints k F)) (hmember : chi ∈ upperSeries t)
    (hR : ∀ (a : MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x) beta,
      beta∈series t → ∀ n,
      R0 (Irr.automorphism ((E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) a) beta).closureValue n=
        R0 beta.closureValue ((originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) a.val).symm n))
    (phi : MulAut (fixedPoints k F)) (period : ℕ)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi period)
    (hsub : Subgroup.zpowers (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)=Subgroup.zpowers (phi^selectedPower phi chi))
    {p : ℕ} [CharP k p]
    (qSize rootCount : ℕ) (hqSize : 1 < qSize)
    (hrootCount : rootCount=0 ∨ rootCount=1 ∨ rootCount=3)
    (hS : TrialityOriginalFiniteOrderProperR50.primePart p
      (Nat.card (fixedPoints k F))=qSize^12)
    (hL : TrialityOriginalFiniteOrderProperR50.primePart p
      (Nat.card (fixedPoints k FL))=qSize^rootCount),
    let choice := selected k F FL FD dualLevi semisimple upperSeries series R0 hDL hGalois t ht hFt connected hconnected hLevi chi hmember
    let H := (((SelectorStabilizerGeometryR2.automorphisms choice.val.2).comap (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper)).map (MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x).subtype)
    let d := TrialityOriginalGeometricPacketR57.original_geometric_data K k G sigma F m hroot hDomainG D x representative himage FL hLang hDomainL hFL hcomm hupper
      FD series dualOperator hcov hrational t y0 tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
      hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
      hpartition R0 chi choice.val.2 choice.val.1.toNat choice.property.1 choice.property.2.1
      choice.property.2.2.2 hR phi period recognition hsub H rfl haorder
    let a0 := FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
    let E : Subgroup (Ambient a0 ⧸ normal a0) := ⊤
    let am := action (normal a0) E d.data.upper
    let bm := TrialityCoprimeOriginalLowerR47.lowerAction
      (normal a0) H E d.data.upper d.data.upper_mem
    let hbm := TrialityCoprimeOriginalLowerR47.lowerAction_val
      (normal a0) H E d.data.upper d.data.upper_mem
    let Nm := EvenDOriginalAmbientFibreR44.normal am
    let Hm := EvenDOriginalAmbientFibreR44.lower am
      (actualTorus (normal a0) H E) bm hbm
    let psiD := TrialityOriginalGeometricActionR57.correctedEnd (hroot:=hroot) d
    let Dd := withEnd D0 psiD
    let Ed := parabolicWithEnd D0 F hQuotient E0 psiD
    let hpower : psiD ^ (m - 1 + 1) = F := by
      have hm : 0 < m := by
        rw [← haorder]
        exact orderOf_pos _
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hm)]
      exact d.ambient_power
    let cU := EvenDOriginalLeviRadicalActionR57.leviRadical
      (F := K) (K := k) Dd F hQuotient Ed
    let hcU := EvenDOriginalLeviRadicalActionR57.leviRadical_normalizes
      (F := K) (K := k) Dd F hQuotient Ed
    let skew : TrialityOriginalSkewSourceR50.SkewData k Nm (Nm.subgroupOf Hm) :=
      set_option backward.isDefEq.respectTransparency true in
      let eN := TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv
        a0 E d.data.upper
      let eL := TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
        a0 H E d.data.upper d.data.upper_mem d.data.lower
      EvenDOriginalDLOperatorR57.varying (F := K) (K := k)
        Dd (m - 1) F hpower hQuotient hProduct Ed cU hcU eN eL
    ∀(hLeviNormalizes : ∀ l : base k ⟶ (D.group x).X,
      ∃ c : Aut U, HomogeneousQuotientTranslationsR8.Normalizes k
        (i:=iU) (pointMap k (D.inclusion x) l) c.hom)
    (hPred : IsReduced (CyclicEndomorphismFixedR8.product G (m-1+1)).X.left)
    (V : Grp (Over (Spec (CommRingCat.of k))))
    (j : V ⟶ CyclicEndomorphismFixedR8.product G (m-1+1))
    (hj : IsClosedImmersion j.hom.hom.left)
    (qImage : CyclicEndomorphismFixedR8.product U (m-1+1) ⟶ V)
    (hImageSquare : qImage ≫ j=
      SkewEndomorphismNaturalityR8.productMap iU (m-1+1) ≫
        SkewGroupSchemeFixedR8.skewEnd G (1 : Aut G)
          (TrialityOriginalGeometricActionR57.correctedEnd (hroot:=hroot) d) (m-1+1))
    (hImageInjective : Function.Injective qImage.hom.hom.left.appTop)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
    (C : PublishedCompactSupport k p) (ell : CoefficientPrime p)
    (hp : p.Prime) (hInt : IntegerTraceInput C)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hPublishedOrdinary : OrdinaryInput Published C),
    let hOrdinary : ∀ beta ∈ TrialityOriginalCoprimeSourceR50.coprimeSeries
      a0 H E d.data.upper d.data.upper_mem d.data.lower (series t),
      FiniteBimoduleContractionR8.contract
        (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).target ell
          (TrialityOriginalSkewSourceR50.comparisonData skew).targetAction)
        (beta : _ → ℂ)=TrialityOriginalCoprimeSourceR50.ordinary
          a0 H E d.data.upper d.data.upper_mem d.data.lower R0 beta := by
      run_tac do
        liftM (m := IO) do
          IO.eprintln "FEIT_ORDINARY_BOUNDARY 50_HORDINARY_PROOF_ENTRY"
          (← IO.getStderr).flush
      intro beta _
      run_tac do
        liftM (m := IO) do
          IO.eprintln "FEIT_ORDINARY_BOUNDARY 60_AFTER_HORDINARY_INTRO"
          (← IO.getStderr).flush
      let eN := TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv
        a0 E d.data.upper
      let eL := TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
        a0 H E d.data.upper d.data.upper_mem d.data.lower
      funext n
      have h := EvenDOriginalDLOperatorR57.varying_ordinary (F := K) (K := k)
        Dd (m - 1) F hpower hQuotient hProduct Ed cU hcU eN eL
        hBackground hDescent hOrbit Published hConstruction hp C hSupport hIso
        hPublishedOrdinary ell beta n
      run_tac do
        liftM (m := IO) do
          IO.eprintln "FEIT_ORDINARY_BOUNDARY 70_AFTER_HORDINARY_PARENT_APPLICATION"
          (← IO.getStderr).flush
      have hModel := original_induction_withEnd_eq
        D0 F hQuotient E0 psiD (m - 1) hpower Published
      run_tac do
        liftM (m := IO) do
          IO.eprintln "FEIT_ORDINARY_BOUNDARY 75_AFTER_HMODEL_CONSTRUCTION"
          (← IO.getStderr).flush
      have hValue := congrArg
        (fun (T : (fixedPoints k FL → cyclotomicClosure) →ₗ[cyclotomicClosure]
            (fixedPoints k F → cyclotomicClosure)) =>
          (T (VirtualFiberProduct.pullbackIrr eL.symm beta).closureValue (eN n) : ℂ))
        hModel
      have hFinal := h.trans hValue
      run_tac do
        liftM (m := IO) do
          IO.eprintln "FEIT_ORDINARY_BOUNDARY 80_AFTER_HORDINARY_INDUCTION_IDENTIFICATION"
          (← IO.getStderr).flush
      simpa only [eN, eL, TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv_apply,
        TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv_label,
        TrialityOriginalCoprimeSourceR50.ordinary] using! hFinal
    ∀(hRadical : _)
    (hBrauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J),
    let source := TrialityOriginalGeometricSourceR57.originalSource (hroot:=hroot)
      d iU hsquare hLeviNormalizes hiU hGft hGqc hGaff hPred V j hj qImage
      hImageSquare hImageInjective hQuotient hOrbit phi chi hsub (series t)
      choice.property.1 R0 choice.val.1.toNat choice.property.2.1
      (hGalois t ht hFt choice.val.2 choice.property.1)
      C ell hp hInt skew hSupport hIso hOrdinary hRadical hBrauer
    ∃ (b : Bool) (theta : Irr (fixedPoints k FL))
      (P : CyclotomicMatchedPairRealization (fixedPoints k F) chi.realization
        (characterStabilizer chi)),
      b=choice.val.1 ∧ theta=choice.val.2 ∧ theta∈series t ∧
      (∀ n, chi n=((-1 : cyclotomicClosure)^b.toNat*R0 theta.closureValue n : ℂ)) ∧
      chi.field≤theta.field ∧ P.pair.alpha.field=theta.field := by
  intro D0 E0 R0 dualLevi semisimple upperSeries hDL hGalois ht hFt connected
    hconnected hLevi chi hmember hR phi period recognition hsub p instChar
    qSize rootCount hqSize hrootCount hS hL
    choice H d a0 E am bm hbm Nm Hm psiD Dd Ed hpower cU hcU skew
    hLeviNormalizes hPred V j hj qImage hImageSquare hImageInjective hOrbit
    C ell hp hInt hSupport hIso hPublishedOrdinary hOrdinary hRadical hBrauer source
  exact TrialityOriginalGeometricConclusionR57.original_selected_geometric_coprime
    K k G sigma F m hroot hDomainG D x representative himage FL hLang hDomainL
    hFL hcomm hupper FD series dualOperator hcov hrational t y0 tauL hrep hsquare
    hTauDominant hLeviReduced z hz hdual hinner q hq iDual Lstar qstar hqstar
    quotientDual hfaithful hcentral htransport hpartition R0 dualLevi semisimple
    upperSeries hDL hGalois ht hFt connected hconnected hLevi chi hmember hR
    phi period recognition hsub haorder (p := p) qSize rootCount hqSize hrootCount hS hL
    U iU hLeviNormalizes hiU hGft hGqc hGaff hPred V j hj qImage hImageSquare
    hImageInjective hQuotient hOrbit C ell hp hInt skew hSupport hIso
    hOrdinary hRadical hBrauer

end Feit.TrialityOriginalOrdinaryConclusionR58
