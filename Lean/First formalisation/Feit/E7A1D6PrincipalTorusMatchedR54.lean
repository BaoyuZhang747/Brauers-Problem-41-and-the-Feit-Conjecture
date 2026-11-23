import Feit.E7A1D6PrincipalFixedUpperR54
import Feit.E6RationalBorelMatchedR44
import Feit.UniqueSelectedIrrR2

/-! Principal A1D6: choose one upper from the original rational source, derive
its rational field from coefficient fixedness, then use that SAME upper with
the actual Tdelta lower carrier and its internally constructed trivial line.
The internal HC Borel is not the lower carrier. Natural actor/cover geometry,
actual torus factorisation/properness and original population remain internal;
this theorem asserts neither all84 exhaustion nor full actor identification. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6PrincipalTorusMatchedR54
open Representation
open CyclicAutomorphismAmbient (Ambient)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftInflatedSourceR14 (lowerAction)
open E7A1D6PrincipalFixedUpperR54

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28

variable {G : Type} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (theta : C.levi J →* ℚˣ)
  (hcusp : Cuspidal C J (linearCharacterRepresentation (complexLine theta)))
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))

local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)


include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hAmbient hHP in
/- The HC parabolic remains internal to the upper construction. Tdelta is
the independently specified original torus supplement on the actual smaller S.
The natural actor equivalence and inflation map are geometry inputs, not a
matched-pair or a character-stabilizer conclusion. -/
theorem exists_principal_torus_matched
    (hinv : ∀ l, theta (lowerAction F.phi (C.levi J) 1 (F.levi_map J)
      (Subgroup.one_mem _) l) = theta l)
    (chi : Irr G) (hchi : chi.field = ⊥)
    (hocc : Feit.characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b J))
        (standardInflated C (geo) J hJ (linearCharacterRepresentation (complexLine theta)))).character
      (chi : G → ℂ) ≠ 0)
    {N : Type} [Group N] [Finite N]
    (S Tdelta : Subgroup G)
    [(E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers F.phi).subtype S).Normal]
    (hTdelta : ∀ a : Subgroup.zpowers F.phi, ∀ t, t ∈ Tdelta → a.val t ∈ Tdelta)
    (hcover : ∀ g : G, ∃ s ∈ S, ∃ t ∈ Tdelta, s * t = g)
    (hproper : S ⊓ Tdelta < S)
    (rhoS : OrdinaryIrreducibleCharacter S)
    (hchiS : ∀ s : S, chi (s : G) = rhoS.character s)
    (A : Subgroup (MulAut N)) (hAinner : ∀ n : N, MulAut.conj n ∈ A)
    (e : Ambient F.phi ≃* A)
    (hS : (E6LiteralNormalRestrictionR44.embedded
      (Subgroup.zpowers F.phi).subtype S).map e.toMonoidHom =
        CentralInflationGeometryR11.innerSubgroup A hAinner)
    (proj : N →* G)
    (hinner : ∀ n : N, e.symm (CentralInflationGeometryR11.innerMap A hAinner n) =
      SemidirectProduct.inl (proj n))
    (chiN : OrdinaryIrreducibleCharacter N)
    (hInfl : ∀ n : N, chi (proj n) = chiN.character n)
    (hAA : BrauerRealisationInput A)
    (hSub : ∀ U : Subgroup (Ambient F.phi), BrauerRealisationInput U)
    (hASub : ∀ U : Subgroup A, BrauerRealisationInput U) :
    ∃ Xhat : Irr (Ambient F.phi),
      (∀ g, Xhat (SemidirectProduct.inl g) = chi g) ∧
      Xhat.field = ⊥ ∧
      ∃ Q : CyclotomicMatchedPairRealization N chiN A,
        Q.pair.alpha.field = ⊥ ∧ Q.pair.alpha.degree = 1 := by
  obtain ⟨thetaHat, htheta, hgen, Xhat, hX, hInv, hFixed⟩ :=
    exists_principal_fixed_upper C hstruct hroot hlevi hconnected hproduct
      htwo hunramified hequal hG1 hG2 F J hJ theta hcusp hAmbient hHP
      hinv chi hchi hocc
  have hXF : Xhat.field ≤ ⊥ := by
    apply (Irr.field_le_iff_galois_fixed_numberField_r2 hAmbient Xhat ⊥ bot_le).mpr
    intro sigma
    exact hFixed sigma.val
  have hXS (s : S) : Xhat (SemidirectProduct.inl (s : G)) = rhoS.character s :=
    (hX (s : G)).trans (hchiS s)
  have hXN (n : N) :
      Xhat (e.symm (CentralInflationGeometryR11.innerMap A hAinner n)) = chiN.character n := by
    rw [hinner, hX]
    exact hInfl n
  obtain ⟨Q, hQfield, hQdegree⟩ := E6RationalBorelMatchedR44.same_upper_matched
    (Subgroup.zpowers F.phi).subtype S Tdelta hTdelta hcover hproper
    Xhat rhoS hXS hXF A hAinner e hS chiN hXN hAmbient hAA hSub hASub
  exact ⟨Xhat, hX, le_antisymm hXF bot_le, Q, hQfield, hQdegree⟩

end Feit.E7A1D6PrincipalTorusMatchedR54
