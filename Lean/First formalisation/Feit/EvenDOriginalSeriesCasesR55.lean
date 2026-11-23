import Feit.EvenDSplitOriginalCasesR55
import Feit.EvenDGraphGeometricCoverClauseR55
import Feit.EvenDTwoGeometricCoverClauseR55
import Feit.EvenDA2OriginalSeriesCoverR55

/-! Same-cover original characteristic-two D assembly, extended by the three
split-D graph routes. Each new constructor carries the exact raw antecedents
of an already constructed same-character cover clause. It never takes its
matched pair or source conclusion as an input.

The full-source geometric route is generic; applying it to the A1-cubed or
the A=A3 toral/A1 branch still requires the actual corresponding raw data.
The mixed route retains the same two geometric sources and common Levi.
The A2 route now derives all three field inclusions from the same original
central line and Galois series, and derives the model-cover map through its
actual projection under the precise characteristic-two multiplier input.
Actual cohomology, series, model and full-actor data remain INTERNAL.
The previous split, fullGraph and mixedGraph branches are unchanged.
No family classification, all-character inhabitant or whole-family theorem
is claimed. Twisted 3D4(q) is a different family and is not imported here. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.EvenDOriginalSeriesCasesR55
open EvenDOriginalBranchEmbeddingR46 EvenDOriginalCommonOrdinaryR47
open VirtualDiagonalCentralizer CoprimeMultiplicitySourceGeometryR2
open ClassicalCompactSupportInterfaceR8 F4EqualTorusStabilizerR35
open EvenDRightTorusProjectorR44 IsotypicStabilizerTraceR2
open EvenDTrialityA2InvarianceR44
open EvenDTrialityA2FieldsR44 (line)

local instance (T : Type) [Finite T] : Fintype T := Fintype.ofFinite T
local instance {S B : Type} [Group S] [Group B] [Finite S] [Finite B]
    (a : B →* MulAut S) : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm

inductive RawCase (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple)
    (rho0 : OrdinaryIrreducibleCharacter cover.Carrier) : Prop where
  | previous (D : EvenDSplitOriginalCasesR55.RawCase simple cover rho0) :
      RawCase simple cover rho0
  | fullGraph
    {S : Type} [Group S] [Finite S] (chi : Irr S)
  (H : Subgroup (fullAmbient chi)) (M : Subgroup S)
  (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
  (E : Set (Irr M)) (s : ℕ)
  (D : EvenDOriginalQuotientSourceR48.Source chi H M R E s)
    (f : ℕ) (hf : 0 < f)
    (hS2 : (Nat.card S).factorization 2 = 12 * f)
    (hM2 : (Nat.card D.M).factorization 2 ≤ 3 * f)
    (hfull : ∀ u : fullAmbient chi, ∃ n : S, ∃ z : D.B,
      u.val = MulAut.conj n * D.a z)
    (hBrauer : ∀ (V : Type) [Group V] [Finite V], BrauerRealisationInput V)
    (e : S ≃* cover.Carrier)
    (htrace : ∀ x, chi x = rho0.character (e x)) : RawCase simple cover rho0

  | mixedGraph
    {S : Type} [Group S] [Finite S] (chi : Irr S)
  (H : Subgroup (fullAmbient chi)) (M : Subgroup S)
  (hM : H.comap (inner chi)=M) (hcentre : Subgroup.center S=⊥)
  (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
  (E : Set (Irr M)) (s : ℕ)
  (G2 G3 : EvenDOriginalQuotientSourceR48.Source chi H M R E s)
    (hindex2 : (Subgroup.map (quotientProjection (fullNormal chi)) G2.lower).index=3) (hindex3 : (Subgroup.map (quotientProjection (fullNormal chi)) G3.lower).index=2)
    (hproper : M ≠ ⊤)
    (hUnique : ∃! beta : Irr M, beta ∈ E ∧
      ∀ g, chi g=((-1 : cyclotomicClosure)^s * R beta.closureValue g : ℂ))
    (hStable : ∀ h : H, ∀ beta : Irr M, beta ∈ E →
      Irr.domainConjugate (lowerAction chi H M hM hcentre h) beta ∈ E)
    (hCovariance : ∀ h : H, ∀ beta : Irr M, beta ∈ E → ∀ g : S,
      R (Irr.domainConjugate (lowerAction chi H M hM hcentre h) beta).closureValue g=
        R beta.closureValue (h.val.val g))
    (hGalois : ∀ beta : Irr M, beta ∈ E →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (g : S),
        R (fun m => tau (beta.closureValue m)) g=tau (R beta.closureValue g))
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
    (e : S ≃* cover.Carrier)
    (htrace : ∀ x, chi x = rho0.character (e x)) : RawCase simple cover rho0

  | a2
    {S B TU TL : Type} [Group S] [Group B] [CommGroup TU] [CommGroup TL]
  [Finite S] [Finite B] [Finite TU] [Finite TL]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S) = a z m)
  (cU : B →* MulAut TU) (cL : B →* MulAut TL)
  (etaU : Irr TU) (etaL : Irr TL)
  (hetaU : ∀ z t, etaU (cU z t) = etaU t)
  (hetaL : ∀ z t, etaL (cL z t) = etaL t)
  {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
  (hp : p.Prime) (C : PublishedCompactSupport k p) (hInt : IntegerTraceInput C)
  (XU XL : Geometry k) (ell : CoefficientPrime p)
  (actionU : Carrier a cU →* CategoryTheory.Aut XU.obj)
  (actionL : Carrier b cL →* CategoryTheory.Aut XL.obj)
    (hdegreeU : etaU.degree = 1) (hdegreeL : etaL.degree = 1)
    (RU : VirtualCharacter S) (RL : VirtualCharacter M)
    (hDLU : ∀ n : S, (Nat.card TU : ℂ)⁻¹ * ∑ t : TU, etaU t *
      eulerTrace C XU ell actionU (SemidirectProduct.inl (n,t)) =
        VirtualCharacter.character RU n)
    (hDLL : ∀ m : M, (Nat.card TL : ℂ)⁻¹ * ∑ t : TL, etaL t *
      eulerTrace C XL ell actionL (SemidirectProduct.inl (m,t)) =
        VirtualCharacter.character RL m)
    (chi : Label → Irr S) (beta : Label → Irr M)
    (epsilon q delta : ℤ) (hepsilon : epsilon * epsilon = 1)
    (hq : 2 ≤ q) (hdelta : delta = 1 ∨ delta = -1)
    (hdegreeBeta : ∀ l, ((beta l).degree : ℤ) = degree q delta l)
    (scale : ℚ) (hscale : scale ≠ 0)
    (hdegreeChi : ∀ l, ((chi l).degree : ℚ) = scale * (degree q delta l : ℚ))
    (hseriesChi : ∀ z l, Irr.domainConjugate (a z) (chi l) ∈ Set.range chi)
    (hseriesBeta : ∀ z l, Irr.domainConjugate (b z) (beta l) ∈ Set.range beta)
    (hsupport : RL.support ⊆ {beta .trivial, beta .middle, beta .steinberg})
    (htrivial : RL (beta .trivial) = 1) (hsteinberg : RL (beta .steinberg) = delta)
    (hdegreeRL : VirtualCharacter.degree RL = delta * (q+delta) * (q^2+delta*q+1))
    (htrans : ∀ l, RU (chi l) = epsilon * RL (beta l))
    (Actor : Subgroup ((S ⋊[a] B) ⧸ EvenDOriginalAmbientFibreR44.normal a))
    (hindex : Actor.index = 3)
    (G2 : EvenDOriginalPreimageSourceR48.Source
      (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab)
      Actor (EvenDOriginalVirtualMatchedR44.upper a (chi .middle))
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab (beta .middle)))
    (hproper : M ≠ ⊤) (hcentre : Subgroup.center S = ⊥)
    (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z = 1)
    (hfull : ∀ l, ∀ f : fullAmbient (chi l), ∃ n : S, ∃ z : B,
      f.val = MulAut.conj n * a z)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
    (hGalUpper : ∀ sigma l, Irr.galoisConjugate (hBrauer S) sigma (chi l) ∈ Set.range chi)
    (lam : M →* ℂˣ) (horder : orderOf lam = 3)
    (series : (M →* ℂˣ) → Set (Irr M))
    (hlabels : series lam = Set.range beta)
    (hdisjoint : ∀ eta theta rho, rho ∈ series eta → rho ∈ series theta → eta = theta)
    (hcovariance : ∀ sigma l, Irr.galoisConjugate (hBrauer M) sigma (beta l) ∈
      series (LinearCharacterGalois.coefficient sigma lam))
    (iU : TU →* M) (iL : TL →* M)
    (hEtaU : etaU = line (lam.comp iU)) (hEtaL : etaL = line (lam.comp iL))
    (l : Label)
    (hM : FixedCoverDerivedR36.TrivialMultiplierInput simple.Carrier)
    (model : S ≃* simple.Carrier)
    (htrace : ∀ x, chi l x =
      (EvenDOriginalProjectionCoverR55.modelOrdinary simple cover hM model rho0).character x) : RawCase simple cover rho0

theorem prescribed_cover_clause (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple) (rho0 : OrdinaryIrreducibleCharacter cover.Carrier)
    (data : RawCase simple cover rho0)
    (B0 : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (hnil : Group.IsNilpotent B0)
    (hB0 : B0 ≤ rho0.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier rho0
      (B0.comap (outerAutomorphismMap cover.Carrier))) := by
  cases data with
  | previous D =>
      exact EvenDSplitOriginalCasesR55.prescribed_cover_clause simple cover rho0 D B0 hnil hB0
  | fullGraph chi H M R E s D f hf hS2 hM2 hfull hBrauer e htrace =>
      exact EvenDGraphGeometricCoverClauseR55.prescribed_cover_clause
        chi H M R E s D f hf hS2 hM2 hfull hBrauer simple cover rho0 e htrace B0 hnil hB0

  | mixedGraph chi H M hM hcentre R E s G2 G3 hindex2 hindex3 hproper hUnique hStable hCovariance hGalois hBrauer e htrace =>
      exact EvenDTwoGeometricCoverClauseR55.prescribed_cover_clause
        chi H M hM hcentre R E s G2 G3 hindex2 hindex3 hproper hUnique hStable hCovariance hGalois hBrauer simple cover rho0 e htrace B0 hnil hB0

  | a2 a M b hab cU cL etaU etaL hetaU hetaL hp C hInt XU XL ell actionU actionL hdegreeU hdegreeL RU RL hDLU hDLL chi beta epsilon q delta hepsilon hq hdelta hdegreeBeta scale hscale hdegreeChi hseriesChi hseriesBeta hsupport htrivial hsteinberg hdegreeRL htrans Actor hindex G2 hproper hcentre houter hfull hBrauer hGalUpper lam horder series hlabels hdisjoint hcovariance iU iL hEtaU hEtaL l hM model htrace =>
      exact EvenDA2OriginalSeriesCoverR55.prescribed_cover_clause
        a M b hab cU cL etaU etaL hetaU hetaL hp C hInt XU XL ell actionU actionL hdegreeU hdegreeL RU RL hDLU hDLL chi beta epsilon q delta hepsilon hq hdelta hdegreeBeta scale hscale hdegreeChi hseriesChi hseriesBeta hsupport htrivial hsteinberg hdegreeRL htrans Actor hindex G2 hproper hcentre houter hfull hBrauer hGalUpper lam horder series hlabels hdisjoint hcovariance iU iL hEtaU hEtaL l simple cover hM model rho0 htrace B0 hnil hB0

/-- Conditional assembly only: the original all-character raw case factory
is a separate internal obligation, not a cited background theorem. -/
theorem source_condition (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple)
    (hcases : ∀ rho : OrdinaryIrreducibleCharacter cover.Carrier, RawCase simple cover rho) :
    CyclotomicSourceConditionOnCover cover.cover := by
  intro rho B hnil hB
  exact prescribed_cover_clause simple cover rho (hcases rho) B hnil hB

theorem has_source (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple)
    (hcases : ∀ rho : OrdinaryIrreducibleCharacter cover.Carrier, RawCase simple cover rho) :
    HasCyclotomicSource simple := ⟨cover, source_condition simple cover hcases⟩

end Feit.EvenDOriginalSeriesCasesR55
