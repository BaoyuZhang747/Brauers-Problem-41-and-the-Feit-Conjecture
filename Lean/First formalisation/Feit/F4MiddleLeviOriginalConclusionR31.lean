import Feit.F4MiddleLeviMatchedAssemblyR31
import Feit.F4MiddleLeviConstituentActionR31
import Feit.F4MiddleLeviRationalFieldsR31
import Feit.CyclicLeviInvariantExtensionR31

/-! The two exchanged middle-Levi constituents on the original F4 group.
The same rational source constructs its exceptional intertwiner; the full
Hecke realization constructs the five characters and their action. Rational
primitive ranges give their fields, and character invariance constructs the
ordinary-square Levi extension used by the original fixed-pair theorem.
No character permutation, rational field conclusion, cyclic extension, or
matched pair is supplied as an input. Original group/HC dictionaries remain
the explicit independent source boundary. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.F4MiddleLeviOriginalConclusionR31
open Representation EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterOffGammaRawReverseR15
open CarterOriginalCharacterExtensionR25 CarterConnectedCentreFixedPairR28
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (Aut : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)

local notation "S" => fixed sigma (2 * f)
local notation "gamma" => automorphism sigma (2 * f) hr
local notation "Q0" => ((2 : ℚ) ^ f) ^ 3

variable {I V W : Type*} [Fintype I]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {P : RootPairing I ℚ V W} [P.IsCrystallographic] [P.IsReduced]
  {base : P.Base} {D : BNSubgroups (fixed sigma (2 * f))} (C : RootCoordinates P base D)
  (hstruct : StructuralDomain C 2)
  (hroot : RootTransporterSignature C 2) (hlevi : StandardLeviSignature C 2)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C 2)
  (htwo : FixedBaseTwoSignature C 2)
  (hunramified : FixedBaseUnramifiedSignature C 2)
  (hequal : FixedBaseEqualDegreeSignature C 2)
  (hG1 : ReducedGeometrySignature C 2) (hG2 : AdditiveGeometrySignature C 2)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hF : F.phi = (automorphism sigma (2 * f) hr) ^ 2)
  (J : Finset I) (hJ : J ⊆ base.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (rhoQ : Representation ℚ (C.levi J) (Fin d → ℚ))
  (e : Representation.Equiv (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ) rho)
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic base J) 1))

local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)
local notation "Z" => standardInflated C (geo) J hJ rho
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic base J))
  (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho)
local notation "CP" => Representation.coindV (Subgroup.subtype (C.parabolic base J))
  (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho)

set_option Elab.async false

include Aut hconnected hproduct htwo hunramified hequal hG1 hG2 hirr hcusp
  F hF rhoQ e hAmbient hHP in
theorem exists_original_exchanged_realizations
    (hP : (C.parabolic base J).map (gamma).toMonoidHom = C.parabolic base J)
    (hL : (C.levi J).map (gamma).toMonoidHom = C.levi J)
    (hU : ∀ x ∈ C.radical base J, gamma x ∈ C.radical base J)
    (hinv : ∀ l : C.levi J,
      rho.character (subgroupEquiv gamma (C.levi J) (C.levi J) hL l) = rho.character l)
    (hsplit : B2RationalSplitModelInputR30.Input Q0)
    (w : Fin 2 → D.W)
    (hpair : ∀ i, pairStabilizes C J rho (w i)) (hwne : ∀ i, w i ≠ 1)
    (hcoset : ∀ i, ∃ p0 q0 : C.parabolic base J,
      gamma (C.representative (w i)) =
        (p0 : S) * C.representative (w (Fin.revPerm i)) * (q0 : S))
    (A : Fin 2 → IntertwiningMap R R)
    (hsupport : ∀ i, A i ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic base J) Z (C.representative (w i)))
    (hquad : ∀ i, (A i).toLinearMap * (A i).toLinearMap =
      ((Q0 : ℂ) - 1) • (A i).toLinearMap + (Q0 : ℂ) • 1)
    (Phi : ℂ ⊗[ℚ] B2RationalSplitModelInputR30.Hecke Q0 ≃ₐ[ℂ] IntertwiningMap R R)
    (hPhi : ∀ i, Phi (1 ⊗ₜ[ℚ] CoxeterHeckePresentationR2.generator ℚ
      (CoxeterMatrix.B 2) (fun _ => Q0) i) = A i) :
    ∃ chars : B2RationalSplitModelInputR30.Label → Irr S,
      Function.Injective chars ∧
      (∀ chi : Irr S, characterInnerProduct
        (Representation.ind (Subgroup.subtype (C.parabolic base J)) Z).character
        (chi : S → ℂ) ≠ 0 ↔ ∃! i, chars i = chi) ∧
      (∀ i g, chars i (gamma g) = chars (B2SimpleGeneratorSwapR30.swapLabel i) g) ∧
      (∀ i, (chars i).field = ⊥) ∧
      ∀ a b : Bool, a ≠ b →
        characterStabilizer (chars (.inl (a, b))) =
          (CyclicSquareAmbientR19.squareSubgroup gamma).map Aut.equivalence.toMonoidHom ∧
        Nonempty (CyclotomicMatchedPairRealization S (chars (.inl (a, b))).realization
          (characterStabilizer (chars (.inl (a, b))))) := by
  classical
  letI := hirr
  letI : IsIrreducible (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ) :=
    isIrreducible_of_representationEquiv e
  letI : ((C.radical base J).subgroupOf (C.parabolic base J)).Normal :=
    ((geo).full J hJ).normal
  have hBN := hstruct.2.2.2.2.1
  have hQ : 1 < Q0 := one_lt_pow₀
    (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) (by omega : f ≠ 0)) (by decide)
  obtain ⟨TQ, T, hTQ, hmodel, hT⟩ :=
    F4MiddleLeviRationalSourceR30.exists_original_inflated_intertwiner
      C (geo) J hJ gamma hP hL hU rhoQ rho e hinv
  obtain ⟨chars, hinj, hchars, hcover, hswap⟩ :=
    F4MiddleLeviConstituentActionR31.exists_original_characters
      C (geo) pin J hJ rho hBN (hproduct hstruct) (hroot hstruct)
      gamma hP T hT Q0 hQ hsplit w hpair hwne hcoset A hsupport
        (fun i => by simpa only [Rat.cast_pow] using hquad i) Phi hPhi
  letI : Nontrivial rho.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.levi J)) rho.asModule
  letI : Nontrivial (Fin d → ℂ) := rho.asModuleEquiv.symm.toEquiv.nontrivial
  letI : Nontrivial CP :=
    (CoinductionSupport.supportedUnit_injective (C.parabolic base J) Z).nontrivial
  have hAne (i : Fin 2) : A i ≠ 0 := by
    intro hz
    have hq0 : (Q0 : ℂ) ≠ 0 := by
      simpa only [Rat.cast_pow] using
        (Rat.cast_ne_zero (α := ℂ)).mpr (lt_trans zero_lt_one hQ).ne'
    apply smul_ne_zero hq0 (one_ne_zero : (1 : Module.End ℂ CP) ≠ 0)
    simpa [hz] using (hquad i).symm
  have hout (i : Fin 2) : C.representative (w i) ∉ C.parabolic base J := by
    intro hi
    exact hwne i (CarterStableWallOutsideParabolicR16.eq_one_of_stable_lift_mem
      C hBN (hproduct hstruct) (hroot hstruct) (geo) pin J hJ (w i) (hpair i).1 hi)
  have hfields := F4MiddleLeviRationalFieldsR31.original_fields_eq_bot
    (C.parabolic base J) (C.levi J) (C.radical base J) le_sup_left le_sup_right
    ((geo).full J hJ).disjoint ((geo).full J hJ).product rhoQ rho e hsplit
    (fun i => C.representative (w i))
    (fun i => CarterPairCoefficientR15.representative_mem_normalizer
      C hBN (hroot hstruct) J rho (w i) (hpair i)) hout
    (fun i => CarterOriginalSupportR16.stable_overlap
      C hBN (hproduct hstruct) (hroot hstruct) (geo) pin J hJ (w i) (hpair i).1)
    (fun i => CarterPairCoefficientR15.character_fixed
      C hBN (hroot hstruct) J rho (w i) (hpair i))
    Phi A hPhi hsupport hAne hQ (fun i => by
      simpa only [pow_two, Rat.cast_pow, standardInflated, LeviSplit.projection,
        ParabolicLeviProjectionR13.inflate] using! hquad i)
    chars hchars
  have hinvLift (l : C.levi J) : rho.character
      (CyclicLiftInflatedSourceR14.lowerAction gamma (C.levi J) 1 hL
        (Subgroup.one_mem _) l) = rho.character l := by
    have he : CyclicLiftInflatedSourceR14.lowerAction gamma (C.levi J) 1 hL
        (Subgroup.one_mem _) l = subgroupEquiv gamma (C.levi J) (C.levi J) hL l := by
      apply Subtype.ext
      change CyclicLiftSourceTransportR14.action gamma
        (CyclicLiftGeometryR14.lift gamma (1 : S)) (l : S) = gamma (l : S)
      simp only [CyclicLiftSourceTransportR14.action_lift, map_one, one_mul]
    rw [he]
    exact hinv l
  have hXi : ∃ Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ),
      ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l := by
    rw [hF]
    exact CyclicLeviInvariantExtensionR31.exists_square_representation
      gamma (C.levi J) hL rho hirr hinvLift
  obtain ⟨Xi, hext⟩ := hXi
  let scalarChars : Bool × Bool → Irr S := fun ab => chars (.inl ab)
  have hscalar : Function.Injective scalarChars := fun a b hab => Sum.inl.inj (hinj hab)
  have hscalarSwap (a b : Bool) (g : S) :
      scalarChars (b, a) (gamma g) = scalarChars (a, b) g :=
    hswap (.inl (b, a)) g
  refine ⟨chars, hinj, hcover, hswap, hfields, ?_⟩
  intro a b hab
  refine ⟨F4MiddleLeviCharacterInertiaR30.mixed_stabilizer
    sigma f hr Aut scalarChars hscalar hscalarSwap a b hab, ?_⟩
  have hocc : characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base J)) Z).character
      (scalarChars (a, b) : S → ℂ) ≠ 0 :=
    (hcover (scalarChars (a, b))).mpr ⟨.inl (a, b), rfl, fun j hj => hinj hj⟩
  have hfield : (scalarChars (a, b)).field ≤ (sourceCharacter C J rho hirr).field := by
    change (chars (.inl (a, b))).field ≤ _
    rw [hfields]
    exact bot_le
  exact F4MiddleLeviMatchedAssemblyR31.realization_of_derived_data
    sigma f hr Aut C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal
    hG1 hG2 F hF J hJ rho hirr hcusp Xi hext hAmbient hHP
    (w 0) (hpair 0) (hwne 0) scalarChars hscalar hscalarSwap a b hab hocc hfield

end Feit.F4MiddleLeviOriginalConclusionR31
