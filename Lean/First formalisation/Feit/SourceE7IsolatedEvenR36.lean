import Feit.E7IsolatedEvenLineR36
import Feit.E7IsolatedEvenToralR36
import Feit.E7IsolatedJordanTransportR36
import Feit.E7SameReturnCancellationR36

/-! The original even E7 isolated series: one actual dual parameter and
full rational centralizer determine the SAME principal-series character and
split-torus line. The canonical lift and that line construct the literal
lower YY; the generic Carter square-q theorem extends the SAME character.
Its common return is cancelled using that YY, then actual field recognition
supplies the full original automorphism image. No rank-two/four caller is used. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.SourceE7IsolatedEvenR36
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

variable {X0 : Type*} [Group X0] (sigma : X0 →* X0) (f : ℕ) (hf : 0 < f)
  [Fintype (fixed sigma f)]
  (Aut : G2OriginalIsolatedOddR29.FieldRecognition (automorphism sigma f hf) f)
  {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {base : P.Base} {D : BNSubgroups (fixed sigma f)} (C : RootCoordinates P base D)
  (hstruct : StructuralDomain C 2)
  (hroot : RootTransporterSignature C 2) (hlevi : StandardLeviSignature C 2)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C 2) (htwo : FixedBaseTwoSignature C 2)
  (hunramified : FixedBaseUnramifiedSignature C 2) (hequal : FixedBaseEqualDegreeSignature C 2)
  (hG1 : ReducedGeometrySignature C 2) (hG2 : AdditiveGeometrySignature C 2)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hF : F.phi = automorphism sigma f hf)
  {Tstar Dstar : Type*} [Group Tstar] [Group Dstar]
  (iota : Tstar →* Dstar) (hiota : Function.Injective iota)
  (duality : Tstar ≃* (C.levi ∅ →* ℂˣ)) (sstar : Tstar)
  (hs : orderOf (iota sstar) = 3)
  (lam : C.levi ∅ →* ℂˣ) (hdual : lam = duality sstar)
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

include Aut hF hconnected hproduct htwo hunramified hequal hG1 hG2 hBA hdual hiota hs hminus in
theorem exists_original_even
    (heven : Even f) (hq : Fintype.card k = 2 ^ f)
    (hphiT : ∀ l : C.levi ∅, F.phi (l : S) = (l : S) ^ 2)
    (hNpoint : ∀ l : C.levi ∅, (n : S) * (l : S) * (n : S)⁻¹ = (l : S)⁻¹)
    (hcard : Fintype.card T = 7)
    (hinput : CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput C
      (geo) (hBN) (root))
    (hBH : BrauerRealisationInput (carrier F.phi (C.levi ∅) (n : S)))
    (A : T → IntertwiningMap R R) (param : T → ℚ)
    (a : T → ℕ) (ha : ∀ i j, ¬Even (M i j) → a i = a j)
    (hparam : ∀ i, param i = (Fintype.card k : ℚ) ^ a i)
    (sqrtq : ℝ)
    (Phi : CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M
      (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
        ((Polynomial.X : Polynomial ℂ) ^ (2 * a i))) ≃ₐ[RatFunc ℂ]
          (Module.End (RatFunc ℂ) V0 × B))
    (Psi : CoxeterHeckePresentationR2.Algebra ℂ M
      (fun i => ((Fintype.card k : ℝ) : ℂ) ^ a i) ≃ₐ[ℂ] IntertwiningMap R R)
    (hPsi : ∀ i, Psi (CoxeterHeckePresentationR2.generator ℂ M
      (fun j => ((Fintype.card k : ℝ) : ℂ) ^ a j) i) = A i)
    {Label U Wj : Type*} [Group Wj] [Fintype Wj]
    (JJ : F4IsolatedJordanAdapterR34.JordanSource (iota sstar) F.phi 3
      (fun _ : Label => (0, 0)))
    (nj : Dstar) (hnj : nj * iota sstar * nj⁻¹ = (iota sstar)⁻¹)
    (unipotent : Label → Irr (Subgroup.centralizer ({iota sstar} : Set Dstar)))
    (hrational : ∀ i x, ∃ q : ℚ, unipotent i x = (q : ℂ))
    (cover : U → Subgroup.centralizer ({iota sstar} : Set Dstar))
    (hres : Function.Injective (fun i => fun x => unipotent i (cover x)))
    (rhoj : Label → Irr Wj) (Rj : Wj → U → ℂ) (scale : Label → ℂ) (z : Wj)
    (hformula : ∀ i x, unipotent i (cover x) =
      scale i * ∑ w : Wj, rhoj i (w * z) * Rj w x)
    (pj : Wj) (hpz : Commute pj z) (oppositionj fieldj : U → U)
    (hopposition : ∀ i x,
      unipotent (JJ.conjugationLabel (iota sstar)⁻¹ nj i) (cover x) =
        unipotent i (cover (oppositionj x)))
    (hoppositionR : ∀ w x, Rj w (oppositionj x) = Rj (pj * w * pj⁻¹) x)
    (hfieldj : ∀ i x, unipotent (JJ.fieldLabel i) (cover x) =
      unipotent i (cover (fieldj x)))
    (hfieldR : ∀ w x, Rj w (fieldj x) = Rj w x)
    (hcoefficient : ∀ tau i x,
      unipotent (JJ.coefficientLabel tau i) x = tau (unipotent i x))
    (hidentity : ∀ i, JJ.conjugationLabel (iota sstar) 1 i = i)
    (hchoice : ∀ t w v, w * iota sstar * w⁻¹ = t → v * iota sstar * v⁻¹ = t →
      JJ.conjugationLabel t w = JJ.conjugationLabel t v)
    (hparameter : JJ.fieldParameter = (iota sstar)⁻¹)
    (index : Label)
    (chi : Irr S) (hchi : chi = JJ.character (iota sstar) index)
    (v : OrdinaryIrreducibleCharacter W0)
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
    ∃ YY : carrier F.phi (C.levi ∅) (n : S) →* ℂˣ,
      (∀ l : C.levi ∅, YY (lowerHom F.phi (C.levi ∅) (n : S) l) = lam l) ∧
      YY (CyclicLiftQuotientR14.generator F.phi (C.levi ∅) (n : S)) = 1 ∧
      (OrdinaryIrreducibleCharacter.ofLinearCharacter YY).field = cyclotomicField 3 ∧
      ∃ XX : Irr (Ambient F.phi),
        (∀ g : S, XX (SemidirectProduct.inl g) = chi g) ∧
        (∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
          FixesFieldInCyclotomicClosure (cyclotomicField 3) tau →
            Irr.galoisConjugate hBA tau XX = XX) ∧
        ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
          Q.pair.alpha.field = cyclotomicField 3 ∧
            HEq (fun a : Q.ambient => (Q.pair.upper.character a : ℂ)) (fun a : Ambient F.phi => XX a) ∧
            HEq (fun h : Q.lower => (Q.pair.lower.character h : ℂ))
              (fun h : carrier F.phi (C.levi ∅) (n : S) => (YY h : ℂ)) := by
  classical
  letI : IsIrreducible rho := hirr
  have AF : G2OriginalIsolatedOddR29.FieldRecognition F.phi f := by rw [hF]; exact Aut
  obtain ⟨_hnormal, hfix, hsquare⟩ :=
    G2SplitOriginalGeometryR31.canonical_lift_conditions C F (longest) 2 (by decide)
  obtain ⟨hn2, hlam, hFp, hN⟩ :=
    E7IsolatedEvenToralR36.original_toral_conditions F.phi (C.levi ∅) (n : S)
      (F.levi_map ∅) (hnorm) hfix hsquare hphiT hNpoint iota hiota duality sstar hs
  rw [← hdual] at hlam hFp hN
  have hpow : (n : S) ^ f ∈ C.levi ∅ :=
    G2SplitCubicConditionsR31.power_mem_of_even (C.levi ∅) (n : S) hsquare f heven
  obtain ⟨_hlift, YY, hYY, hYYgen, hYYfield, hext⟩ :=
    E7IsolatedEvenLineR36.exists_cubic_line F.phi (C.levi ∅) (n : S)
      (F.levi_map ∅) (hnorm) f heven AF.order hfix hn2 lam hlam hFp hN
  let Xi := linearCharacterRepresentation YY
  obtain ⟨hrat, hinv⟩ := E7IsolatedJordanTransportR36.rational_and_field_invariant
    (iota sstar) hs F.phi (fun _ : Label => (0, 0)) JJ nj hnj
    unipotent hrational cover hres rhoj Rj scale z hformula pj hpz
    oppositionj fieldj hopposition hoppositionR hfieldj hfieldR
    hcoefficient hidentity hchoice hparameter
  have hRat : chi.field ≤ ⊥ := by rw [hchi]; exact hrat index
  have hInvariant : ∀ g : S, chi (F.phi g) = chi g := by
    rw [hchi]
    exact hinv index
  have hlamfield : (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).field =
      cyclotomicField 3 := G2SplitCubicConditionsR31.linear_field_eq_cyclotomic_three lam hlam
  have hfield : chi.realization.field ≤
      (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).field := by
    rw [Irr.realization_field]
    exact hRat.trans bot_le
  have hsq : IsSquare (Fintype.card k) := by
    obtain ⟨m, hm⟩ := heven
    refine ⟨2 ^ m, ?_⟩
    rw [hq, hm, pow_add]
  have hcusp : Cuspidal C ∅ rho := by
    intro J hJ0
    exact (Finset.not_ssubset_empty J hJ0).elim
  have hind : (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) (Z)).character =
      (R).character := Representation.char_iso (FiniteIndexInductionEquiv.equiv (C.parabolic base ∅) (Z))
  have hoc : characterInnerProduct (R).character chi.realization.representation.character ≠ 0 := by
    change characterInnerProduct (R).character chi.realization.character ≠ 0
    rw [Irr.realization_character, ← hind]
    exact hocc
  obtain ⟨S0, alpha, hWallXi⟩ := hWall Xi hext
  obtain ⟨weight, c, _hw, _hconj, _hz, _hc, _hrational, hSquare⟩ :=
    CarterOriginalOppositeMatchedPairR29.exists_opposite_pair (V := V0) (B := B)
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F ∅ hJ rho hirr hcusp hminus n hn Xi hext hinput
      (hconnected.whole ∅ hJ 1 rho hirr hcusp) T hT hlin hextreme hgen hBA hBH
      A param S0 alpha hWallXi a ha hparam sqrtq Phi Psi.toAlgHom hPsi
      chi.realization v hoc hScope hOne hPositive (hLongest Xi hext)
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi ∅) (n : S) (F.levi_map ∅) (hnorm)
  obtain ⟨E, hEi, hEinl, hreturn, hmatched⟩ :=
    hSquare hsq f heven AF.order hfix hpow
  let XX := CyclicLiftOppositeMatchedPairR28.upperCharacter F.phi chi.realization E hEi
  let lowerIrr := CyclicLiftOppositeMatchedPairR28.lowerCharacter F.phi (C.levi ∅) (n : S)
    (OrdinaryIrreducibleCharacter.ofLinearCharacter lam) Xi hext
  have hLower : lowerIrr = Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter YY) := by
    apply Irr.ext
    intro h
    rfl
  have hLowerField : lowerIrr.field = cyclotomicField 3 := by
    rw [hLower, Irr.field_ofOrdinary]
    exact hYYfield
  have hLowerNonzero (h : carrier F.phi (C.levi ∅) (n : S)) : lowerIrr h ≠ 0 := by
    rw [hLower]
    change (OrdinaryIrreducibleCharacter.ofLinearCharacter YY).character h ≠ 0
    rw [OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
    exact Units.ne_zero _
  have hXX (g : S) : XX (SemidirectProduct.inl g) = chi g :=
    (congrArg (LinearMap.trace ℂ (Fin chi.realization.dimension → ℂ)) (hEinl g)).trans
      (congrFun chi.realization_character g)
  have hXXfixed (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (htau : FixesFieldInCyclotomicClosure (cyclotomicField 3) tau) :
      Irr.galoisConjugate hBA tau XX = XX := by
    have hLam : FixesFieldInCyclotomicClosure
        (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).field tau := by
      rw [hlamfield]
      exact htau
    have hChi : FixesFieldInCyclotomicClosure chi.realization.field tau :=
      fun z hz => hLam z (hfield hz)
    have hLow : Irr.galoisConjugate hBH tau lowerIrr = lowerIrr := by
      apply (Irr.galoisConjugate_eq_self_iff hBH tau lowerIrr).mpr
      rw [hLowerField]
      exact htau
    exact E7SameReturnCancellationR36.upper_fixed_of_common_return
      F.phi (C.levi ∅) (n : S) (F.levi_map ∅) (hnorm) f AF.order hfix hpow
      XX lowerIrr hBA hBH tau hLow hLowerNonzero (hreturn tau hLam hChi)
  letI : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hproper := (G2SplitOriginalGeometryR31.borel_and_torus_proper
    C (hBN) (hproduct hstruct) (root) (hg) pin (choices) rho T hT).2
  obtain ⟨Q0, _hAlpha, hAf, hupper, hlower⟩ := hmatched
    (G2SplitOriginalGeometryR31.outer_inf_inner_eq_bot F.phi f AF)
    (G2SplitOriginalGeometryR31.center_eq_bot F.phi f AF) hproper hfield
  have hstab := G2OriginalIsolatedOddR29.stabilizer_eq_top F.phi f AF chi hInvariant
  let Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi) := {
    ambient := Ambient F.phi
    normal := normal F.phi
    lower := carrier F.phi (C.levi ∅) (n : S)
    normalEquiv := (normalEquiv F.phi).symm
    actionGroup := conjugationImage (normal F.phi)
    pair := Q0
    action_image := (G2OriginalIsolatedOddR29.action_image F.phi f AF).trans hstab.symm }
  refine ⟨YY, hYY, hYYgen, hYYfield, XX, hXX, hXXfixed, Q, hAf.trans hlamfield, ?_, ?_⟩
  · apply heq_of_eq
    funext a
    exact hupper a
  · apply heq_of_eq
    funext h
    exact (hlower h).trans (OrdinaryIrreducibleCharacter.ofLinearCharacter_character YY h)

end Feit.SourceE7IsolatedEvenR36
