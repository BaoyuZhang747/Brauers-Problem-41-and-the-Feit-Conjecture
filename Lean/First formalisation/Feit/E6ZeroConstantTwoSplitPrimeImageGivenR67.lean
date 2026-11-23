import Feit.E6ZeroConstantTwoSplitTorusGivenR66
import Feit.E6OriginalPrimeImageDomainR67

/-! Original characteristic-two split SAME-chiQ caller with constructed prime image.
The precise original folded B3, literal v2 multiplication and its prime image
feed the accepted original image construction once. Its chosen restriction,
base-(1,1) Domain, Frobenius squares, point range and representative facts feed
the accepted torus caller once. All other Atlas, series, actor and cover inputs
and the prescribed chiQ/full stabilizer remain unchanged. No desired image,
Domain, selected character or matched realization is supplied. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6ZeroConstantTwoSplitPrimeImageGivenR67

private abbrev primeBaseChange (k : Type) [Field k] [Algebra (ZMod 2) k] :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) k)))).mapGrp

-- Reuse the exact stored original v2 proof; no coordinate proof is rerun here.
local macro "cachedOriginalV2Pairings" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.E6OriginalPrimeImageDomainR67
    `Feit.E6OriginalPrimeImageDomainR67.original_v2_zero_pairings)).raw⟩

open E6ZeroOriginalConstantPacketR59 E6ZeroCyclicLabelsR53

open scoped MatrixGroups
open E6ZeroOrientedJordanInputsR57
open NumberField AbelianTwoSemidirectGeometry E6ZeroNeutralParameterOrderR56
open OrdinaryCharacterAction IntegralFunctionBasis ResidueBrauerCharacter

variable {U : Type*} [Group U] [Finite U]
  (unipotent : Triple 3 → Irr U) (hinjective : Function.Injective unipotent)
  (hrational : ∀ i, (unipotent i).field ≤ ⊥)
  (hU : BrauerRealisationInput U)
  (coefficientLabel : Gamma → Triple 3 → Triple 3)
  (hlabel : ∀ sigma i, Irr.galoisConjugate hU sigma (unipotent i) =
    unipotent (coefficientLabel sigma i))


variable {Gtilde : Type} {JDual : Type*} [Group Gtilde] [Finite Gtilde] [Group JDual]
  (jParameter : JDual) (hs : orderOf jParameter = 3)
  (hcommon : Monoid.exponent JDual = Monoid.exponent Gtilde)
  (J : JDual → Triple 3 → Irr Gtilde) (hT : BrauerRealisationInput Gtilde)
  (exponent : Gamma → ℕ)
  (hcoprime : ∀ sigma, Nat.Coprime (exponent sigma) (Monoid.exponent Gtilde))
  (hroot : ∀ sigma (z : cyclotomicClosure), z ^ Monoid.exponent Gtilde = 1 →
    sigma z = z ^ exponent sigma)
  (hSV : ∀ sigma r, Nat.Coprime r (Monoid.exponent Gtilde) →
    (∀ z : cyclotomicClosure, z ^ Monoid.exponent Gtilde = 1 → sigma z = z ^ r) →
    ∀ i, Irr.galoisConjugate hT sigma (J jParameter i) = J (jParameter ^ r) (coefficientLabel sigma i))
  (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta 3)


variable (dualTorus : Subgroup JDual) (hsTorus : jParameter ∈ dualTorus)
  (conjugationLabel : JDual → JDual → Triple 3 → Triple 3)
  (hconjugation : ∀ t w, jParameter ∈ dualTorus → w ∈ Subgroup.normalizer (dualTorus : Set JDual) →
    w * jParameter * w⁻¹ = t → ∀ i,
    J t (conjugationLabel t w i) = J jParameter i)
  (v : JDual) (hvTorus : v ∈ Subgroup.normalizer (dualTorus : Set JDual))
  (hvs : v * jParameter * v⁻¹ = jParameter⁻¹)
  (hflip : ∀ i, conjugationLabel jParameter⁻¹ v i = flip i)


variable (phiT gammaT : MulAut Gtilde)
  (hfieldJ : ∀ i g, J jParameter i g = J (jParameter ^ 2) i (phiT.symm g))
  (hgraphJ : ∀ i g, J jParameter i g = J jParameter (flip i) (gammaT.symm g))



variable {N S O P Q : Type} [Group N] [Group S] [Group O] [Group P]
  [Group Q] [Finite Q] [Group.IsPerfect Q] [Finite N] [Finite S] [Finite O] [Finite P]
  [IsCyclic O] [IsMulCommutative P]
  (phi : O × P →* MulAut N) (action : O × P →* MulAut S)
  (q : N →* S) (hq : Function.Surjective q)
  (hqaction : ∀ e, q.comp (phi e).toMonoidHom = (action e).toMonoidHom.comp q)

include hinjective hrational hlabel hs hcommon hcoprime hroot hSV hzeta
  hsTorus hconjugation hvTorus hvs hflip hfieldJ hgraphJ
  phi action q hq hqaction in
/-- The fixed-label original branch for the prescribed centre-trivial
character, using the actual forward regular-dual quotient and a universal
restriction clause at explicit eligible lifts. Selection, ordinary matrix
descent, the three labels and return to the full stabilizer are deductions. -/
theorem from_original_prime_image_character
    (M : Subgroup Gtilde) [M.Normal] [IsMulCommutative (Gtilde ⧸ M)]
    (Eset : Set (Irr Gtilde)) (hfamily : ∀ l, J jParameter l ∈ Eset)
    (uniform : E6ZeroOrientedClassicalRestrictionR58.Source
      M Eset (J jParameter) hfamily unipotent)
    (label0 : Triple 3) (hconstant : Fixed label0)
    (eNM : N ≃* M) (eQN : Q ≃* N)
    {Z : Type*} [Group Z]
    (F tau : Z →* Z)
    (i : S →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m : ℕ) [NeZero f]
    (hf : f = m * 2 ^ e)
    (coords : (O × P) ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (hfieldCoord : coords field = (Multiplicative.ofAdd 1, 1))
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL phi))
    (hA : BrauerRealisationInput (S ⋊[action] (O × P)))
    (hpower : (SemidirectProduct.inr field : S ⋊[action] (O × P)) ^ (2 ^ e) ∈ (middleL action))
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (kAlg : Type) [Field kAlg] [CharP kAlg 2] [Algebra (ZMod 2) kAlg]
    (Galg Mfixed : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of kAlg))))
    (iM : Mfixed ⟶ Galg)
    (K : Type) [Field K] [Fintype K] [Algebra K kAlg] [IsAlgClosed kAlg]
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (phiAlg : CategoryTheory.End Galg) (FM : CategoryTheory.End Mfixed)
    (hDomain : FiniteModelSteinbergR11.Domain K kAlg Mfixed FM)
    (hFM : iM ≫ phiAlg = FM ≫ iM)
    (gammaAlg : CategoryTheory.Aut Galg) (hgamma : iM ≫ gammaAlg.hom = iM)
    (w : AlgebraicSchemeActionR8.base kAlg ⟶ Mfixed.X)
    (B0 Tminus Tplus : Subgroup (AlgebraicSchemeActionR8.base kAlg ⟶ Galg.X))
    (hcentralBT : ∀ x ∈ B0, ∀ y ∈ Tminus, Commute x y)
    (hgammaB0 : ∀ x ∈ B0, GroupSchemeFixedPointActionR8.pointAut kAlg gammaAlg x = x)
    (hgammaTminus : ∀ x ∈ Tminus, GroupSchemeFixedPointActionR8.pointAut kAlg gammaAlg x = x)
    (hinter : ∀ x, x ∈ B0 ⊔ Tminus → x ∈ Tplus → x = 1)
    (AtlasSp6 : Type*) [Group AtlasSp6] (hAtlas : ∃ a : AtlasSp6, orderOf a = 8)
    (piAlg : (AlgebraicSchemeActionR8.base kAlg ⟶ Galg.X) →* Z)
    (hpiF : ∀ x, piAlg (GroupSchemeFixedPointActionR8.pointEnd kAlg phiAlg x) = F (piAlg x))
    (hpiGamma : ∀ x, piAlg (GroupSchemeFixedPointActionR8.pointAut kAlg gammaAlg x) = tau (piAlg x))
    (hkerAlg : ∀ x, piAlg x = 1 → x ∈ Tplus)
    (hcube : ∀ x, piAlg x = 1 → x ^ 3 = 1)
    (G2 B02 Gm2 BG2 : Grp (Over (Spec (CommRingCat.of (ZMod 2)))))
    (eG : (primeBaseChange kAlg).obj G2 ≅ Galg)
    (jB2 : B02 ⟶ G2)
    (cocharacter : E6TwistedAntiOriginalCoordinatesR52.Vec → (Gm2 ⟶ G2))
    (invGm2 : Aut Gm2)
    (hNeg : ∀ v, cocharacter (-v) = invGm2.hom ≫ cocharacter v)
    (j2 : BG2 ⟶ G2) (F_G2 : End G2) (F_BG2 : End BG2)
    (hPrimeNatural : j2 ≫ F_G2 = F_BG2 ≫ j2)
    (hphi : eG.hom ≫ phiAlg = (primeBaseChange kAlg).map F_G2 ≫ eG.hom)
    (n : AlgebraicSchemeActionR8.base kAlg ⟶ Galg.X)
    (hpoint : E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w = n)
    (hn : n ^ 2 = 1)
    (hFn : GroupSchemeFixedPointActionR8.pointEnd kAlg phiAlg n = n)
    (V : Grp (Over (Spec (CommRingCat.of kAlg))))
    (iB : (primeBaseChange kAlg).obj B02 ⟶ V) (iV : V ⟶ Galg) (gammaV : Aut V)
    (hBfactor : (primeBaseChange kAlg).map jB2 ≫ eG.hom = iB ≫ iV)
    (hFolded : iB ≫ gammaV.hom = iB)
    (hConjV : iV ≫ (GroupSchemeImageNormalizerR8.innerIso kAlg Galg n).hom = gammaV.hom ≫ iV)
    (hPinned : ∀ v,
      ((primeBaseChange kAlg).map (cocharacter v) ≫ eG.hom) ≫
        (GroupSchemeImageNormalizerR8.innerIso kAlg Galg n).hom =
      (primeBaseChange kAlg).map (cocharacter (-E6TwistedAntiOriginalCoordinatesR52.gamma v)) ≫ eG.hom)
    (multiplication : ∀ v : E6TwistedAntiOriginalCoordinatesR52.Vec,
      (∀ i : Fin 4, E6TwistedAntiOriginalCoordinatesR52.cartan.mulVec v
        ((![1,2,3,4] : Fin 4 → Fin 6) i) = 0) →
      ((primeBaseChange kAlg).obj B02 ⨯ (primeBaseChange kAlg).obj Gm2 ⟶ Galg))
    (hMultiplication : ∀ v hv, (multiplication v hv).hom.hom =
      ((prod.fst : (primeBaseChange kAlg).obj B02 ⨯ (primeBaseChange kAlg).obj Gm2 ⟶
        (primeBaseChange kAlg).obj B02).hom.hom ≫
          ((primeBaseChange kAlg).map jB2 ≫ eG.hom).hom.hom) *
      ((prod.snd : (primeBaseChange kAlg).obj B02 ⨯ (primeBaseChange kAlg).obj Gm2 ⟶
        (primeBaseChange kAlg).obj Gm2).hom.hom ≫
          ((primeBaseChange kAlg).map (cocharacter v) ≫ eG.hom).hom.hom))
    (hClosed : IsClosedImmersion (((primeBaseChange kAlg).map j2 ≫ eG.hom).hom.hom.left))
    (hImage : (multiplication E6TwistedAntiOriginalCoordinatesR52.v2 cachedOriginalV2Pairings).hom.hom.left.ker =
      ((primeBaseChange kAlg).map j2 ≫ eG.hom).hom.hom.left.ker)
    (hPointLift : ∀ z : AlgebraicSchemeActionR8.base kAlg ⟶ ((primeBaseChange kAlg).obj BG2).X,
      ∃ y : AlgebraicSchemeActionR8.base kAlg ⟶
        ((primeBaseChange kAlg).obj B02 ⨯ (primeBaseChange kAlg).obj Gm2).X,
        y ≫ (multiplication E6TwistedAntiOriginalCoordinatesR52.v2 cachedOriginalV2Pairings).hom.hom =
          z ≫ ((primeBaseChange kAlg).map j2 ≫ eG.hom).hom.hom)
    (hB0 : (E6O7GammaFixedLangRootR44.points kAlg Galg ((primeBaseChange kAlg).obj B02)
      ((primeBaseChange kAlg).map jB2 ≫ eG.hom)).range = B0)
    (hTminus : (E6O7GammaFixedLangRootR44.points kAlg Galg ((primeBaseChange kAlg).obj Gm2)
      ((primeBaseChange kAlg).map (cocharacter E6TwistedAntiOriginalCoordinatesR52.v2) ≫ eG.hom)).range = Tminus)
    (hGeomFiniteType : LocallyOfFiniteType ((primeBaseChange kAlg).obj BG2).X.hom)
    (hGeomCompact : QuasiCompact ((primeBaseChange kAlg).obj BG2).X.hom)
    (hGeomSeparated : IsClosedImmersion (pullback.diagonal ((primeBaseChange kAlg).obj BG2).X.hom))
    (hGeomReduced : AlgebraicGeometry.IsReduced ((primeBaseChange kAlg).obj BG2).X.left)
    (hGeomConnected : ConnectedSpace ((primeBaseChange kAlg).obj BG2).X.left)
    (hPrimeFiniteType : LocallyOfFiniteType BG2.X.hom)
    (hPrimeCompact : QuasiCompact BG2.X.hom)
    (hPrimeSeparated : IsClosedImmersion (pullback.diagonal BG2.X.hom))
    (hFrobenius : ∀ (A : CommAlgCat (ZMod 2))
      (x : (algSpec (CommRingCat.of (ZMod 2))).obj (op A) ⟶ BG2.X),
      x ≫ F_BG2.hom.hom = (algSpec (CommRingCat.of (ZMod 2))).map
        (CommAlgCat.ofHom (FiniteField.frobeniusAlgHom (ZMod 2) A)).op ≫ x)
    (eAtlas : ↥(B0 ⊓ (GroupSchemeFixedPointActionR8.pointEnd kAlg
      (GroupSchemeInnerEndR12.innerEnd kAlg Galg
        (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) * phiAlg)).eqLocus
          (MonoidHom.id _)) ≃* AtlasSp6)
    (eT : Tminus ≃* kAlgˣ)
    (hInverseSquare : ∀ t : Tminus,
      GroupSchemeFixedPointActionR8.pointEnd kAlg
        (GroupSchemeInnerEndR12.innerEnd kAlg Galg
          (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) * phiAlg)
        (t : AlgebraicSchemeActionR8.base kAlg ⟶ Galg.X) =
          (t : AlgebraicSchemeActionR8.base kAlg ⟶ Galg.X)⁻¹ ^ 2)
    (htF : ∀ x, tau (F x) = F (tau x))
    (hgraphCoord : coords graph = (1, Multiplicative.ofAdd 1))
    (pi : Q →* S) (hpi : Function.Surjective pi)
    (hkerQ : pi.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hcentral : chiQ.centralCharacter = 1)
    (jAut : Ambient action →* MulAut S) (hjAut : Function.Injective jAut)
    (hconj : ∀ z x, SemidirectProduct.inl (jAut z x) =
      z * SemidirectProduct.inl x * z⁻¹)
    (delta : MulAut S)
    (hform : ∀ a : MulAut S, ∃ b : Ambient action, ∃ k : Fin 3,
      a = jAut b * delta ^ (k : ℕ))
    (lift : Ambient action →* MulAut Q)
    (hlift : ∀ z q, pi (lift z q) = jAut z (pi q))
    (hnoncomm : ¬ IsMulCommutative (normalN action))
    (hSub : ∀ H : Subgroup (Ambient action), BrauerRealisationInput H)
    (hBB : ∀ eta : OrdinaryIrreducibleCharacter Q, BrauerRealisationInput eta.automorphismStabilizer)
    (hBU : ∀ eta : OrdinaryIrreducibleCharacter Q, ∀ H : Subgroup eta.automorphismStabilizer, BrauerRealisationInput H)
    {Vdual G Label : Type} [Group Vdual] [Group G]
    (hCS2 : ∀ eta : Irr N,
      (∀ x : O × P, ∀ n : N, eta (phi x n) = eta n) →
        Nonempty (CharacterExtensions (normalN phi) (bottomCharacter phi eta)))
    (hP : IsPGroup 2 P) (hcardP : Nat.card P = 2 ^ (e + 1))
    (hAN : BrauerRealisationInput (Ambient phi))
    (hNN : BrauerRealisationInput (normalN phi))
    (hI : ∀ t : O × P, orderOf t = 2 → BrauerRealisationInput (involutionGroup phi t))
    (series : Label → Set (Irr N)) (label : Label)
    (hpartition : ∀ s t (chi : Irr N), chi ∈ series s → chi ∈ series t → s = t)
    (perm : O × P → Label → Label)
    (hperm : ∀ e t chi, chi ∈ series t →
      Irr.automorphism (phi e) chi ∈ series (perm e t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (C : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hSerre : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).SerreLatticeIndependenceInput)
    (hNavarro : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).NavarroStableTraceInput (normalN phi))
    (parameter : Label → G) (Fdual : G →* G)
    (semisimple : G → Prop) (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → Vdual →* G) (zeta3 zeta6 : Vdual)
    (h3 : zeta3 ^ 3 = 1) (h6 : zeta6 ^ 6 = 1) (k : Fin 3)
    (b z s : G) (hz : z ∈ Subgroup.center G) (hz3 : z ^ 3 = 1)
    (hneutral : s = (MulAut.conj b) (neutralLift evaluate zeta3 zeta6 k) * z)
    (hparameter : parameter label = s)
    (hsemisimple : semisimple s) (hfixedParameter : Fdual s = s)
    (componentOrder : ℕ)
    (hcomponent : componentOrder ∣ 3)
    (hmodels : ∀ psi : Irr N, ∃ d : ℕ,
      ∃ R : Representation Fbasis N (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (C ell hell).field N))
    (hblocks : ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
      CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks (C ell hell) Fbasis (series t))
    (hCEpublished :
      (∀ psi : Irr N, ∃ d : ℕ, ∃ R : Representation Fbasis N (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n) →
      ∀ t : Label, semisimple (parameter t) → Fdual (parameter t) = parameter t →
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ 2 →
      Nat.Coprime ell componentOrder → Nat.Coprime ell (orderOf (parameter t)) →
      letI : Fact ell.Prime := ⟨hell⟩
      IsBasisOfLattice
        (fun i : Selected (series t) => fun n : PrimeRegularElement (G := N) ell =>
          selectedCharacter i n.val)
        (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
          ((C ell hell).primeRegularRootLift N) (CEblocks ell hell t) => psi.val.val))
    (hpiSquare : ∀ x, pi x = q (eQN x))
    (hStep3 : ∃ theta : Eset, ∃ c : uniform.component,
      Irr.LiesAbove M.subtype
        (Irr.ofOrdinary (chiQ.pullbackOfEquiv (eQN.trans eNM).symm)) theta.val ∧
      uniform.chosen theta = uniform.componentAction c
        (uniform.chosen ⟨J jParameter label0, hfamily label0⟩))
    (deltaN : MulAut N)
    (hdeltaSquare : ∀ n, q (deltaN n) = delta (q n))
    (hPacket : ∀ l : Triple 3, Fixed l →
      ∃ packetTorsor : Torsor C3 (Packet (M.subtype.comp eNM.toMonoidHom) (J jParameter l)),
        letI := packetTorsor
        ∀ (theta : Packet (M.subtype.comp eNM.toMonoidHom) (J jParameter l)) n,
          (generator • theta).val n = theta.val (deltaN n))
    (hN : BrauerRealisationInput N)
    (hgammaSquare : ∀ n, (eNM (phi graph n) : Gtilde) = gammaT (eNM n : Gtilde))
    (hphiSquare : ∀ n, (eNM (phi field n) : Gtilde) = phiT (eNM n : Gtilde))
    (hgammaDelta : ∀ n, deltaN (phi graph n) = phi graph (deltaN.symm n))
    (upSeries : JDual → Set (Irr Gtilde))
    (hCanonicalSeries : ∀ l, J jParameter l ∈ upSeries jParameter)
    (dualQuotient : JDual →* G) (hDualParameter : dualQuotient jParameter = s)
    (jSemisimple : JDual → Prop) (hJSemisimple : jSemisimple jParameter)
    (hRestrictionSeries : ∀ t : Label,
      semisimple (parameter t) → Fdual (parameter t) = parameter t →
      ∀ jLift : JDual, jSemisimple jLift → dualQuotient jLift = parameter t →
      ∀ upper ∈ upSeries jLift, ∀ theta : Irr N,
        Irr.LiesAbove (M.subtype.comp eNM.toMonoidHom) theta upper → theta ∈ series t) :
    ∃ R : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      R.pair.alpha.field = cyclotomicField 24 ∧ R.pair.alpha.degree = 1 := by
  let BG := (primeBaseChange kAlg).obj BG2
  let iBG : BG ⟶ Galg := (primeBaseChange kAlg).map j2 ≫ eG.hom
  let FBG : End BG := (primeBaseChange kAlg).map F_BG2
  have hConstruct := E6OriginalPrimeImageDomainR67.original_prime_image_positive_domain
    kAlg G2 B02 Gm2 BG2 Galg Mfixed eG jB2 cocharacter invGm2 hNeg
    j2 F_G2 F_BG2 hPrimeNatural phiAlg hphi iM w n hpoint hn hFn B0 Tminus f (NeZero.pos f)
    V iB iV gammaV hBfactor hFolded hConjV hPinned multiplication hMultiplication
    hClosed hImage hPointLift hB0 hTminus hGeomFiniteType hGeomCompact hGeomSeparated
    hGeomReduced hGeomConnected hPrimeFiniteType hPrimeCompact hPrimeSeparated hFrobenius
  let psiBG : End BG := hConstruct.choose
  have hData := hConstruct.choose_spec
  have hPrimeBG : FiniteModelSteinbergR11.Domain (ZMod 2) kAlg BG FBG := hData.2.1
  have hBGF : iBG ≫ phiAlg = FBG ≫ iBG := hData.2.2.1
  have hBGPsi : iBG ≫ (GroupSchemeInnerEndR12.innerEnd kAlg Galg
      (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) * phiAlg) = psiBG ≫ iBG :=
    hData.2.2.2.1
  have hBimage : (E6O7GammaFixedLangRootR44.points kAlg Galg BG iBG).range = B0 ⊔ Tminus :=
    hData.2.2.2.2.1
  have hnActual : (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) ^ 2 = 1 :=
    hData.2.2.2.2.2.1
  have hFnActual : GroupSchemeFixedPointActionR8.pointEnd kAlg phiAlg
      (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) =
        E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w := hData.2.2.2.2.2.2.1
  letI : IsClosedImmersion iBG.hom.hom.left := hClosed
  letI : Mono iBG := GroupSchemeImageAutomorphismR8.inclusion_mono kAlg iBG
  exact E6ZeroConstantTwoSplitTorusGivenR66.from_original_torus_character
    (U := U) (unipotent := unipotent) (hinjective := hinjective) (hrational := hrational)
    (hU := hU) (coefficientLabel := coefficientLabel) (hlabel := hlabel) (Gtilde := Gtilde)
    (JDual := JDual) (jParameter := jParameter) (hs := hs) (hcommon := hcommon)
    (J := J) (hT := hT) (exponent := exponent) (hcoprime := hcoprime)
    (hroot := hroot) (hSV := hSV) (zeta := zeta) (hzeta := hzeta)
    (dualTorus := dualTorus) (hsTorus := hsTorus) (conjugationLabel := conjugationLabel) (hconjugation := hconjugation)
    (v := v) (hvTorus := hvTorus) (hvs := hvs) (hflip := hflip)
    (phiT := phiT) (gammaT := gammaT) (hfieldJ := hfieldJ) (hgraphJ := hgraphJ)
    (N := N) (S := S) (O := O) (P := P)
    (Q := Q) (phi := phi) (action := action) (q := q)
    (hq := hq) (hqaction := hqaction) (M := M) (Eset := Eset)
    (hfamily := hfamily) (uniform := uniform) (label0 := label0) (hconstant := hconstant)
    (eNM := eNM) (eQN := eQN) (Z := Z) (F := F)
    (tau := tau) (i := i) (hi := hi) (field := field)
    (graph := graph) (hcompat := hcompat) (hgraph := hgraph) (houter := houter)
    (f := f) (e := e) (m := m) (hf := hf)
    (coords := coords) (hfieldCoord := hfieldCoord) (hO := hO) (hL := hL)
    (hA := hA) (hpower := hpower) (hfixed := hfixed) (htF := htF)
    (hgraphCoord := hgraphCoord) (pi := pi) (hpi := hpi) (hkerQ := hkerQ)
    (chiQ := chiQ) (hcentral := hcentral) (jAut := jAut) (hjAut := hjAut)
    (hconj := hconj) (delta := delta) (hform := hform) (lift := lift)
    (hlift := hlift) (hnoncomm := hnoncomm) (hSub := hSub) (hBB := hBB)
    (hBU := hBU) (Vdual := Vdual) (G := G) (Label := Label)
    (hCS2 := hCS2) (hP := hP) (hcardP := hcardP) (hAN := hAN)
    (hNN := hNN) (hI := hI) (series := series) (label := label)
    (hpartition := hpartition) (perm := perm) (hperm := hperm) (Fbasis := Fbasis)
    (C := C) (hSerre := hSerre) (hNavarro := hNavarro) (parameter := parameter)
    (Fdual := Fdual) (semisimple := semisimple) (Good := Good) (hgoodE6 := hgoodE6)
    (evaluate := evaluate) (zeta3 := zeta3) (zeta6 := zeta6) (h3 := h3)
    (h6 := h6) (k := k) (b := b) (z := z)
    (s := s) (hz := hz) (hz3 := hz3) (hneutral := hneutral)
    (hparameter := hparameter) (hsemisimple := hsemisimple) (hfixedParameter := hfixedParameter) (componentOrder := componentOrder)
    (hcomponent := hcomponent) (hmodels := hmodels) (CEblocks := CEblocks) (hblocks := hblocks)
    (hCEpublished := hCEpublished) (hpiSquare := hpiSquare) (hStep3 := hStep3) (deltaN := deltaN)
    (hdeltaSquare := hdeltaSquare) (hPacket := hPacket) (hN := hN) (hgammaSquare := hgammaSquare)
    (hphiSquare := hphiSquare) (hgammaDelta := hgammaDelta) (upSeries := upSeries) (hCanonicalSeries := hCanonicalSeries)
    (dualQuotient := dualQuotient) (hDualParameter := hDualParameter) (jSemisimple := jSemisimple) (hJSemisimple := hJSemisimple)
    (hRestrictionSeries := hRestrictionSeries) (kAlg := kAlg) (Galg := Galg) (Mfixed := Mfixed)
    (iM := iM) (K := K) (hLang := hLang) (phiAlg := phiAlg)
    (FM := FM) (hDomain := hDomain) (hFM := hFM) (gammaAlg := gammaAlg)
    (hgamma := hgamma) (w := w) (B0 := B0) (Tminus := Tminus)
    (Tplus := Tplus) (hcentralBT := hcentralBT) (hgammaB0 := hgammaB0) (hgammaTminus := hgammaTminus)
    (hinter := hinter) (AtlasSp6 := AtlasSp6) (hAtlas := hAtlas) (piAlg := piAlg)
    (hpiF := hpiF) (hpiGamma := hpiGamma) (hkerAlg := hkerAlg) (hcube := hcube)
    (BG := BG) (iBG := iBG) (KB := ZMod 2) (hBimage := hBimage)
    (eAtlas := eAtlas) (eT := eT) (hInverseSquare := hInverseSquare) (hnActual := hnActual) (hFnActual := hFnActual)
    (FBG := FBG) (psiBG := psiBG) (hPrimeBG := hPrimeBG) (hBGF := hBGF)
    (hBGPsi := hBGPsi)

end Feit.E6ZeroConstantTwoSplitPrimeImageGivenR67
