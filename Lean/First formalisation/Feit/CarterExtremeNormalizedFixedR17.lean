import Feit.CarterExtremePositiveNormalizationOverR17
import Feit.CarterNormalizedCoefficientFixedR17

/-! One original-field normalization for an actual extreme positive Gamma ray
is fixed by every pointwise coefficient return from the same lower model.
Its unit and scalar are fixed before every coefficient automorphism. -/
noncomputable section
open scoped Classical
namespace Feit.CarterExtremeNormalizedFixedR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterCoefficientIntertwinerR15
open CarterCoefficientQuadraticDescentR16 CarterGammaCanonicalReflectionR17
open CarterExtremePositiveNormalizationOverR17 ParabolicLeviProjectionR13
open CoinducedSemilinearReturnR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K G I X Y : Type*} [Field K] [CharZero K] [Algebra K ℂ]
  [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (ρ : Representation K (C.levi J) (Fin d → K))
  [Representation.IsIrreducible (coordinateScalarExtension (algebraMap K ℂ) ρ)]
  (q : X ⧸ C.rootSpan J)
  (hq : q ∈ relativeGamma C hgeo longest J (coordinateScalarExtension (algebraMap K ℂ) ρ))

local notation "ρC" => coordinateScalarExtension (algebraMap K ℂ) ρ
local notation "w" => chosenWeyl C hBN hroot hgeo longest J (ρC) q hq
local notation "hp" => chosen_pair C hBN hroot hgeo longest J (ρC) q hq
local notation "n" => C.representative (w)
local notation "split" => hgeo.full b J hJ
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C hBN hroot J (w) (And.left (hp))

variable (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
  (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) (standardLongest C longest))
  (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo) (standardLongest C longest))
  (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo) (standardLongest C longest))
  (hcusp : Cuspidal C J (coordinateScalarExtension (algebraMap K ℂ) ρ))
  (hext : PositiveExtremeRayR17.ExtremePositiveRay
    (positiveRelativeGamma C hgeo longest J (coordinateScalarExtension (algebraMap K ℂ) ρ)) q)

local notation "CP" => Representation.coindV (Subgroup.subtype (C.parabolic b J))
  (ρ.comp (LeviSplit.projection (split)))

include hproduct hcomm hG1 hG2 pin htwo hunramified hequal hcusp hext in
theorem exists_normalized_fixed (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    ∃ S : (Module.End K (Fin d → K))ˣ,
    ∃ hS : ∀ (l : C.levi J) (x : Fin d → K), (S : Module.End K (Fin d → K))
      (ρ (inverseLeviAction (C.levi J) (n) (hn) l) x) =
        ρ l ((S : Module.End K (Fin d → K)) x),
    ∃ cK : K, cK ≠ 0 ∧ ∃ parameter : ℚ, 1 < parameter ∧
      (cK • ambient C hBN hroot hgeo longest J hJ ρ q hq S hS) ^ 2 =
        ((parameter : K) - 1) • (cK • ambient C hBN hroot hgeo longest J hJ ρ q hq S hS) +
          (parameter : K) • 1 ∧
      ∀ (γ : K ≃+* K) (A : (Fin d → K) ≃ₛₗ[RingHomClass.toRingHom γ] (Fin d → K)),
        (∀ (l : C.levi J) (x : Fin d → K), A (ρ l x) = ρ l (A x)) →
        ∀ E : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP,
          (∀ f : CP, (E f).val = pointwise γ A f.val) →
          ∀ f : CP,
            E ((cK • ambient C hBN hroot hgeo longest J hJ ρ q hq S hS) f) =
              (cK • ambient C hBN hroot hgeo longest J hJ ρ q hq S hS) (E f) := by
  obtain ⟨S, hS, cK, hcK, parameter, hparameter, hquad⟩ :=
    CarterExtremePositiveNormalizationOverR17.exists_positive_normalization
      C hBN hroot hgeo longest J hJ ρ q hq hproduct hcomm hG1 hG2 pin
      htwo hunramified hequal hcusp hext z hz
  refine ⟨S, hS, cK, hcK, parameter, hparameter, hquad, ?_⟩
  intro γ A hA E hE f
  have hout := CarterExtremePositiveNormalizationOverR17.representative_not_mem
    C hBN hroot hgeo longest J hJ ρ q hq hproduct pin
  letI : Nontrivial (ρC).asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.levi J)) (ρC).asModule
  letI : Nontrivial (Fin d → ℂ) := (ρC).asModuleEquiv.symm.nontrivial
  have hd : 0 < d := by
    simpa only [Module.finrank_fin_fun] using (Module.finrank_pos (R := ℂ) (M := Fin d → ℂ))
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (split).normal
  let B := (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (split).disjoint (split).product ρ (n) (hn) S.val hS).toLinearMap
  have hquadratic : (cK • B) ^ 2 = ((parameter : K) - 1) • (cK • B) + (parameter : K) • 1 := by
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    funext x
    have hv := congrArg (fun F => (F g).val x) hquad
    change cK • (B (cK • B g)).val x =
      ((parameter : K) - 1) • (cK • (B g).val x) + (parameter : K) • g.val x at hv ⊢
    exact hv
  exact CarterNormalizedCoefficientFixedR17.normalized_fixed_of_value
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (split).disjoint (split).product ρ (n) (hn) S hS γ A hA hout cK hcK
    parameter hparameter hquadratic E hE f

end Feit.CarterExtremeNormalizedFixedR17
