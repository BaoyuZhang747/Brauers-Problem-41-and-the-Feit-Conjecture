import Feit.CarterOriginalOppositeMatchedPairR29
import Feit.CarterConnectedCentreFixedPairR28
import Feit.CarterOriginalPrescribedConstituentFieldR28
import Feit.CyclicLiftInvariantExtensionR31
import Feit.G2SplitOriginalGeometryR31
import Feit.CoinducedSupportedExtensionR16

/-! The opposite branch of the original split cubic series. The two literal
toral inversions construct one Xi on the canonical n*Fp carrier. The SAME
positive specialization supplies both the constituent field and the original
opposite-pair theorem. Canonical normalization is applied to that Xi, and the
extension then gives full character inertia. No n^f=1 assertion is made. -/
noncomputable section
namespace Feit.G2SplitOriginalOppositePairR31
set_option Elab.async false
open Representation EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28 CarterOriginalNormalizedHeckeInputR28
open CarterOppositionQuotientR24 CarterGammaCoxeterSystemR18 CarterGammaWordMinimumR17
open CarterOppositionRadicalExchangeR25
open InvolutionWordLengthR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterCanonicalSourceNormalizationInputR28 HeckeSameLabelSpecializationInputR28
open HeckePrescribedSplittingInputR28 CarterOriginalOppositeMatchedPairR29
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)

private theorem cubic_source_fixed {G : Type*} [Group G] [Fintype G]
    (phi : MulAut G) (L : Subgroup G) (n : G)
    (hL : L.map phi.toMonoidHom = L) (hn : n ∈ Subgroup.normalizer (L : Set G))
    (lam : L →* ℂˣ) (horder : orderOf lam = 3) (p : ℕ) (hp : p % 3 = 2)
    (hFp : ∀ l : L, lam (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = lam l ^ p)
    (hN : ∀ l : L, lam (CoinducedAutomorphismTransportR13.subgroupEquiv
      (MulAut.conj n) L L (Subgroup.mem_normalizer_iff_map_conj_eq.mp hn) l) = (lam l)⁻¹) :
    ∀ l, (linearCharacterRepresentation lam).character (lowerAction phi L n hL hn l) =
      (linearCharacterRepresentation lam).character l := by
  have hthree : lam ^ 3 = 1 := by simpa only [horder] using pow_orderOf_eq_one lam
  have htwo : lam ^ 2 = lam⁻¹ :=
    eq_inv_iff_mul_eq_one.mpr ((pow_succ lam 2).symm.trans hthree)
  have hpow : lam ^ p = lam⁻¹ := by
    calc
      lam ^ p = lam ^ (p % orderOf lam) := (pow_mod_orderOf lam p).symm
      _ = lam⁻¹ := by rw [horder, hp, htwo]
  intro l
  have hcomp : lowerAction phi L n hL hn l =
      CoinducedAutomorphismTransportR13.subgroupEquiv (MulAut.conj n) L L
        (Subgroup.mem_normalizer_iff_map_conj_eq.mp hn)
        (lowerAction phi L 1 hL (Subgroup.one_mem _) l) := by
    apply Subtype.ext
    change CyclicLiftSourceTransportR14.action phi (CyclicLiftGeometryR14.lift phi n) l =
      MulAut.conj n (CyclicLiftSourceTransportR14.action phi
        (CyclicLiftGeometryR14.lift phi 1) l)
    rw [CyclicLiftSourceTransportR14.action_lift, CyclicLiftSourceTransportR14.action_lift]
    simp only [MulAut.mul_apply, MulAut.conj_apply, one_mul, inv_one, mul_one]
  change (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character _ =
    (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character l
  simp only [OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
  rw [hcomp, hN, hFp]
  have hv : lam l ^ p = (lam l)⁻¹ := DFunLike.congr_fun hpow l
  rw [hv, inv_inv]

private theorem matched_of_extension {G : Type*} [Group G] [Fintype G]
    (phi : MulAut G) (f : ℕ) (Aut : G2OriginalIsolatedOddR29.FieldRecognition phi f)
    (L : Subgroup G) (n : G) (hL : L.map phi.toMonoidHom = L)
    (hn : n ∈ Subgroup.normalizer (L : Set G)) (hfix : phi n = n) (hpow : n ^ f ∈ L)
    (lam : OrdinaryIrreducibleCharacter L)
    (Xi : Representation ℂ (carrier phi L n) (Fin lam.dimension → ℂ))
    (hext : ∀ l : L, Xi (lowerHom phi L n l) = lam.representation l)
    (chi : Irr G) (hBA : BrauerRealisationInput (Ambient phi))
    (hBH : BrauerRealisationInput (carrier phi L n))
    (hConclusion : ExtensionConclusion phi L n hL hn f Aut.order hfix hpow
      lam Xi hext chi.realization hBA hBH)
    (houter : Subgroup.zpowers phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : L < ⊤) (hfield : chi.field ≤ lam.field) :
    ∃ Q : CyclotomicMatchedPairRealization G chi.realization (characterStabilizer chi),
      Q.pair.alpha.field = lam.field := by
  classical
  letI := CyclicLiftQuotientR14.lowerNormal phi L n hL hn
  obtain ⟨E, hEi, hEinl, _hreturn, hmatched⟩ := hConclusion
  have hchar (g : G) : E.character (SemidirectProduct.inl g) = chi g :=
    (congrArg (LinearMap.trace ℂ (Fin chi.realization.dimension → ℂ)) (hEinl g)).trans
      (congrFun chi.realization_character g)
  have hinv (g : G) : chi (phi g) = chi g := by
    have hc := congrArg (fun x : normal phi => (x : Ambient phi))
      (conjugation_generator phi g)
    change SemidirectProduct.inr (generatorAut phi) * SemidirectProduct.inl g *
      (SemidirectProduct.inr (generatorAut phi))⁻¹ = SemidirectProduct.inl (phi g) at hc
    calc
      chi (phi g) = E.character (SemidirectProduct.inl (phi g)) := (hchar _).symm
      _ = E.character (SemidirectProduct.inr (generatorAut phi) * SemidirectProduct.inl g *
          (SemidirectProduct.inr (generatorAut phi))⁻¹) := congrArg E.character hc.symm
      _ = E.character (SemidirectProduct.inl g) := E.char_conj _ _
      _ = chi g := hchar g
  obtain ⟨Q0, _hAlpha, hAf, _hupper, _hlower⟩ := hmatched houter hcenter hproper
    (by simpa only [Irr.realization_field] using hfield)
  have hstab := G2OriginalIsolatedOddR29.stabilizer_eq_top phi f Aut chi hinv
  let Q : CyclotomicMatchedPairRealization G chi.realization (characterStabilizer chi) := {
    ambient := Ambient phi
    normal := normal phi
    lower := carrier phi L n
    normalEquiv := (normalEquiv phi).symm
    actionGroup := conjugationImage (normal phi)
    pair := Q0
    action_image := (G2OriginalIsolatedOddR29.action_image phi f Aut).trans hstab.symm }
  exact ⟨Q, hAf⟩

variable {X0 : Type*} [Group X0] (sigma : X0 →* X0) (f : ℕ) (hf : 0 < f)
  [Fintype (fixed sigma f)]
  (Aut : G2OriginalIsolatedOddR29.FieldRecognition (automorphism sigma f hf) f)
  {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {base : P.Base} {D : BNSubgroups (fixed sigma f)} (C : RootCoordinates P base D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p) (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p) (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hF : F.phi = automorphism sigma f hf)
  (lam : C.levi ∅ →* ℂˣ) (hlam : orderOf lam = 3)
  (hminus : ∀ i : I, P.root (C.act C.longest i) = -P.root i)
  (T : Finset (X ⧸ C.rootSpan ∅))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) ∅ (linearCharacterRepresentation lam))
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan ∅)))
  (hextreme : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C
    (original_geometry C hstruct hroot hlevi) (allBaseChoices C) ∅
      (linearCharacterRepresentation lam)) q)
  (hgen : ∀ q ∈ positiveRelativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) ∅ (linearCharacterRepresentation lam), NonnegativeCombination T q)
  (hBA : BrauerRealisationInput (Ambient F.phi))
  {V0 : Type*} [AddCommGroup V0] [Module (RatFunc ℂ) V0]
  [FiniteDimensional (RatFunc ℂ) V0] [Nontrivial V0]
  {B : Type*} [Ring B] [Algebra (RatFunc ℂ) B]

local notation "S" => fixed sigma f
local notation "rho" => linearCharacterRepresentation lam
local notation "hirr" => linearCharacterRepresentation_irreducible lam
local notation "hJ" => (Finset.empty_subset base.support)
local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "root" => hroot hstruct
local notation "choices" => allBaseChoices C
local notation "longest" => standardLongest C (choices)
local notation "n" => C.lift (opposition C (longest) ∅)
local notation "hn" => C.lift_quotient (opposition C (longest) ∅)
local notation "hnorm" => lift_normalizes_levi C (longest) ∅ hJ hminus (hBN) (root) n hn
local notation "R" => CarterOriginalCommutantInterfaceR25.action C (geo) ∅ hJ rho
local notation "Z" => standardInflated C (geo) ∅ hJ rho
local notation "W0" => generated (simple C (hBN) (root) (hg) (choices) ∅ rho T hT)
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C (hBN) (root) (hg) (choices) ∅ rho T hT hlin
local notation "cs" => system C (hBN) (root) (hg) (choices) ∅ hJ rho T hT hlin hextreme hgen

include Aut hF hconnected hproduct htwo hunramified hequal hG1 hG2 hlam hBA in
/-- The prescribed split cubic constituent has an original opposite matched
realization with full ordinary inertia and its exact cubic lower field. -/
theorem exists_original_opposite_pair
    (hp : p % 3 = 2) (hq : Fintype.card k = p ^ f) (hqmod : p ^ f % 3 = 1)
    (hFp : ∀ l : C.levi ∅,
      lam (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _) l) = lam l ^ p)
    (hN : ∀ l : C.levi ∅, lam (CoinducedAutomorphismTransportR13.subgroupEquiv
      (MulAut.conj (n : S)) (C.levi ∅) (C.levi ∅)
        (Subgroup.mem_normalizer_iff_map_conj_eq.mp (hnorm)) l) = (lam l)⁻¹)
    (hcard : Fintype.card T = 2) (ha2 : ∀ i j : T, i ≠ j → M i j = 3)
    (hinput : CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput C
      (geo) (hBN) (root))
    (hBH : BrauerRealisationInput (carrier F.phi (C.levi ∅) (n : S)))
    (A : T → IntertwiningMap R R) (param : T → ℚ)
    (hfamily : NormalizedSupportedFamily C (hBN) (root) (hg) (choices)
      ∅ hJ rho T hT hlin A param)
    (a : T → ℕ) (ha : ∀ i j, ¬Even (M i j) → a i = a j)
    (hparam : ∀ i, param i = (Fintype.card k : ℚ) ^ a i)
    (hscope : WeylParameterScope (cs) (Fintype.card k) a param)
    (hsplit : PrescribedSplittingInput (cs) (Fintype.card k) a param)
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    (sqrtq : ℝ)
    (Phi : CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M
      (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
        ((Polynomial.X : Polynomial ℂ) ^ (2 * a i))) ≃ₐ[RatFunc ℂ]
          (Module.End (RatFunc ℂ) V0 × B))
    (Psi : CoxeterHeckePresentationR2.Algebra ℂ M
      (fun i => ((Fintype.card k : ℝ) : ℂ) ^ a i) ≃ₐ[ℂ] IntertwiningMap R R)
    (hPsi : ∀ i, Psi (CoxeterHeckePresentationR2.generator ℂ M
      (fun j => ((Fintype.card k : ℝ) : ℂ) ^ a j) i) = A i)
    (chi : Irr S) (v : OrdinaryIrreducibleCharacter W0)
    (hocc : characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) (Z)).character
        (chi : S → ℂ) ≠ 0)
    (hScope : SourceScope (cs) a (Fintype.card k : ℝ) sqrtq)
    (hOne : AtOneLabelInput a Phi (cs) v)
    (hPositive : AtPositiveLabelInput (E := IntertwiningMap chi.realization.representation R)
      a Phi (Fintype.card k : ℝ) sqrtq
      ((CarterGammaWholeIsotypicScalarR28.postcomposition R chi.realization.representation).comp
        Psi.toAlgHom))
    (hWall : ∀ (Xi : Representation ℂ (carrier F.phi (C.levi ∅) (n : S)) (Fin 1 → ℂ)),
      (∀ l : C.levi ∅, Xi (lowerHom F.phi (C.levi ∅) (n : S) l) = rho l) →
      ∃ (S0 : T → (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ)) (alpha : T → ℝ),
        CanonicalWallNormalization C (hBN) (root) (hg) (choices) ∅ hJ rho
          F.phi (n : S) Xi T hT A param S0 alpha)
    (hLongest : ∀ (Xi : Representation ℂ (carrier F.phi (C.levi ∅) (n : S)) (Fin 1 → ℂ)),
      (∀ l : C.levi ∅, Xi (lowerHom F.phi (C.levi ∅) (n : S) l) = rho l) →
      ∀ l : List T, (cs).IsReduced l →
      (∀ w : W0, (cs).length w ≤ (cs).length ((cs).wordProd l)) →
      ∃ (Slong : (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ)) (along : ℂ),
        CanonicalLongestNormalization C (hBN) (root) (hg) (choices) ∅ hJ rho
          F.phi (n : S) Xi T hT A param l Slong along) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Q.pair.alpha.field = cyclotomicField 3 := by
  classical
  letI : IsIrreducible rho := hirr
  have AF : G2OriginalIsolatedOddR29.FieldRecognition F.phi f := by rw [hF]; exact Aut
  obtain ⟨heven, hsquare⟩ := G2SplitCubicConditionsR31.even_and_square_of_split_mod_three p f hp hqmod
  have hsquare' : IsSquare (Fintype.card k) := by rw [hq]; exact hsquare
  obtain ⟨_hnormal, hfix, hpow⟩ := G2SplitOriginalGeometryR31.canonical_lift_conditions
    C F (longest) f heven
  have hsource := cubic_source_fixed F.phi (C.levi ∅) (n : S) (F.levi_map ∅)
    (hnorm) lam hlam p hp hFp hN
  obtain ⟨Xi, hext⟩ := CyclicLiftInvariantExtensionR31.exists_representation
    F.phi (C.levi ∅) (n : S) (F.levi_map ∅) (hnorm)
    f AF.order hfix hpow rho hirr hsource
  have hcusp : Cuspidal C ∅ rho := by intro J hJ0; exact (Finset.not_ssubset_empty J hJ0).elim
  have hind : (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) (Z)).character =
      (R).character := Representation.char_iso (FiniteIndexInductionEquiv.equiv (C.parabolic base ∅) (Z))
  have hoc : characterInnerProduct (chi : S → ℂ) (R).character ≠ 0 := by
    rw [characterInnerProduct_comm, ← hind]; exact hocc
  have hparams : (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
      (param i : (⊥ : IntermediateField ℚ ℂ))) =
      (fun i : T => ((Fintype.card k : ℝ) : ℂ) ^ a i) := by
    funext i
    change (param i : ℂ) = ((Fintype.card k : ℝ) : ℂ) ^ a i
    rw [hparam]
    norm_cast
  have hfld := CarterOriginalPrescribedConstituentFieldR28.rational_field_conclusion
    C (hBN) (hproduct hstruct) (root) (hg) pin (choices) ∅ hJ rho T hT hlin
    A param hfamily (cs) a hscope hsplit fieldInput (Or.inl hsquare')
  rw [hparams] at hfld
  have hfield := (hfld Psi hPsi chi hoc).2
  have hoc' : characterInnerProduct (R).character chi.realization.representation.character ≠ 0 := by
    change characterInnerProduct (R).character chi.realization.character ≠ 0
    rw [Irr.realization_character, ← hind]; exact hocc
  obtain ⟨S0, alpha, hWallXi⟩ := hWall Xi hext
  obtain ⟨weight, c, _hw, _hconj, _hz, _hc, _hrational, hSquare⟩ :=
    CarterOriginalOppositeMatchedPairR29.exists_opposite_pair (V := V0) (B := B)
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F ∅ hJ rho hirr hcusp hminus n hn Xi hext hinput
      (hconnected.whole ∅ hJ 1 rho hirr hcusp) T hT hlin hextreme hgen hBA hBH
      A param S0 alpha hWallXi a ha hparam sqrtq Phi Psi.toAlgHom hPsi
      chi.realization v hoc' hScope hOne hPositive (hLongest Xi hext)
  letI : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hproper := (G2SplitOriginalGeometryR31.borel_and_torus_proper
    C (hBN) (hproduct hstruct) (root) (hg) pin (choices) rho T hT).2
  obtain ⟨Q, hQ⟩ := matched_of_extension F.phi f AF (C.levi ∅) (n : S)
    (F.levi_map ∅) (hnorm) hfix hpow (OrdinaryIrreducibleCharacter.ofLinearCharacter lam)
    Xi hext chi hBA hBH (hSquare hsquare' f heven AF.order hfix hpow)
    (G2SplitOriginalGeometryR31.outer_inf_inner_eq_bot F.phi f AF)
    (G2SplitOriginalGeometryR31.center_eq_bot F.phi f AF) hproper hfield
  refine ⟨Q, hQ.trans ?_⟩
  exact G2SplitCubicConditionsR31.linear_field_eq_cyclotomic_three lam hlam

#check exists_original_opposite_pair

end Feit.G2SplitOriginalOppositePairR31
