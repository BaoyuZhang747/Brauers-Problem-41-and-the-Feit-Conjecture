import Feit.E6ZeroConstantTwoSplitPrimeModelGivenR66
import Feit.E6CharacteristicTwoTorusCardR66

/-! Original characteristic-two split GIVEN-character application.
The SAME original Tminus coordinates and inverse-square point action derive
its fixed cardinality three. The accepted prime-model caller is used once,
retaining the prescribed character, SAME representative/Lang construction,
actual Atlas/series/actor/Brauer/cover domains. No fixed-cardinality, generator,
new independent witness, or matched conclusion is supplied. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6ZeroConstantTwoSplitTorusGivenR66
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
theorem from_original_torus_character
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
    (kAlg : Type) [Field kAlg] [CharP kAlg 2]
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
    (BG : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of kAlg))))
    (iBG : BG ⟶ Galg) [Mono iBG]
    (hnActual : (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) ^ 2 = 1)
    (hFnActual : GroupSchemeFixedPointActionR8.pointEnd kAlg phiAlg
      (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) =
        E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w)
    (KB : Type) [Field KB] [Fintype KB] [Algebra KB kAlg]
    (FBG psiBG : CategoryTheory.End BG)
    (hPrimeBG : FiniteModelSteinbergR11.Domain KB kAlg BG FBG)
    (hBGF : iBG ≫ phiAlg = FBG ≫ iBG)
    (hBGPsi : iBG ≫ (GroupSchemeInnerEndR12.innerEnd kAlg Galg
      (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) * phiAlg) = psiBG ≫ iBG)
    (hBimage : (E6O7GammaFixedLangRootR44.points kAlg Galg BG iBG).range = B0 ⊔ Tminus)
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
  have hTcard := E6CharacteristicTwoTorusCardR66.original_torus_card
    kAlg Galg Tminus
    (GroupSchemeInnerEndR12.innerEnd kAlg Galg
      (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) * phiAlg)
    eT hInverseSquare
  exact E6ZeroConstantTwoSplitPrimeModelGivenR66.from_original_prime_model_character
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
    (BG := BG) (iBG := iBG) (KB := KB) (hBimage := hBimage)
    (eAtlas := eAtlas) (hTcard := hTcard) (hnActual := hnActual) (hFnActual := hFnActual)
    (FBG := FBG) (psiBG := psiBG) (hPrimeBG := hPrimeBG) (hBGF := hBGF)
    (hBGPsi := hBGPsi)

end Feit.E6ZeroConstantTwoSplitTorusGivenR66
