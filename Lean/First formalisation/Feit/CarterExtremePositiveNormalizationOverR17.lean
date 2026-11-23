import Feit.CarterCanonicalExtremeQuadraticR17
import Feit.CarterAdmissibleOutsideParabolicR16
import Feit.CarterCoefficientQuadraticDescentR16
import Feit.CarterCoefficientUnitOverR16

/-! An honest positive extreme Gamma ray has an actual normalized coefficient
operator over the original field K. Its unit is constructed over K; the same
mapped unit has the original-carrier positive quadratic, and the trace ratio
descends that same scalar. No ambient standard-wall restriction is imposed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterExtremePositiveNormalizationOverR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterCoefficientIntertwinerR15
open CarterCoefficientQuadraticDescentR16 CarterGammaCanonicalReflectionR17
open CarterOriginalPositiveConjugateR16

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

def ambient (S : (Module.End K (Fin d → K))ˣ)
    (hS : ∀ (l : C.levi J) (x : Fin d → K), (S : Module.End K (Fin d → K))
      (ρ (inverseLeviAction (C.levi J) (n) (hn) l) x) =
        ρ l ((S : Module.End K (Fin d → K)) x)) :
    Module.End K (Representation.coindV (C.parabolic b J).subtype (ρ.comp (split).projection)) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (split).normal
  exact (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (split).disjoint (split).product ρ (n) (hn) S.val hS).toLinearMap

variable (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
  (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) (standardLongest C longest))
  (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo) (standardLongest C longest))
  (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo) (standardLongest C longest))
  (hcusp : Cuspidal C J (coordinateScalarExtension (algebraMap K ℂ) ρ))
  (hext : PositiveExtremeRayR17.ExtremePositiveRay
    (positiveRelativeGamma C hgeo longest J (coordinateScalarExtension (algebraMap K ℂ) ρ)) q)

include hJ hproduct pin in
theorem representative_not_mem : (n) ∉ C.parabolic b J := by
  obtain ⟨a, ha, hqa⟩ := hq
  subst q
  let v := chosenWeyl C hBN hroot hgeo longest J (ρC) (relativeRoot C J a) ⟨a, ha, rfl⟩
  have hpv := chosen_pair C hBN hroot hgeo longest J (ρC) (relativeRoot C J a) ⟨a, ha, rfl⟩
  change C.representative v ∉ C.parabolic b J
  obtain ⟨haJ, base, hbase, hsquare, hpair, hunequal⟩ := ha
  have hw : v = wall C longest base J a :=
    CarterActualWallWeylR17.chosenWeyl_eq_wall
      C hBN hroot hgeo longest J hJ (ρC) base a
      ⟨haJ, base, hbase, hsquare, hpair, hunequal⟩ hbase hpair.1 hsquare
  intro hmem
  have hv : v = 1 := CarterAdmissibleOutsideParabolicR16.eq_one_of_stable_lift_mem
    C hBN hproduct hroot (standardGeometry C hgeo) pin b J hJ v hpv.1 hmem
  exact CarterAdmissibleOutsideParabolicR16.wall_ne_one C longest base J a hbase haJ
    (hw.symm.trans hv)

include hproduct hcomm hG1 hG2 pin htwo hunramified hequal hcusp hext in
theorem exists_positive_normalization (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    ∃ S : (Module.End K (Fin d → K))ˣ,
    ∃ hS : ∀ (l : C.levi J) (x : Fin d → K), (S : Module.End K (Fin d → K))
      (ρ (inverseLeviAction (C.levi J) (n) (hn) l) x) =
        ρ l ((S : Module.End K (Fin d → K)) x),
    ∃ cK : K, cK ≠ 0 ∧ ∃ parameter : ℚ, 1 < parameter ∧
      (cK • ambient C hBN hroot hgeo longest J hJ ρ q hq S hS) ^ 2 =
        ((parameter : K) - 1) • (cK • ambient C hBN hroot hgeo longest J hJ ρ q hq S hS) +
          (parameter : K) • 1 := by
  obtain ⟨S, hS⟩ := CarterCoefficientUnitOverR16.exists_pair_coefficient_unit
    C hBN hroot (algebraMap K ℂ) J ρ (w) (hp)
  let SC := mappedUnit S
  have hSC : ∀ (l : C.levi J) (x : Fin d → ℂ), SC.val
      ((ρC) (inverseLeviAction (C.levi J) (n) (hn) l) x) = (ρC) l (SC.val x) :=
    CarterCoefficientBaseChangeR16.mapped_covariance (C.levi J) ρ (n) (hn) S.val hS
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (split).normal
  obtain ⟨t, ht⟩ := CarterCanonicalExtremeQuadraticR17.exists_positive_normalization
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    J hJ (ρC) inferInstance hcusp q hq hext z hz SC hSC
  obtain ⟨hc, hparameter, hquad⟩ := ht
  letI : Nontrivial (ρC).asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.levi J)) (ρC).asModule
  letI : Nontrivial (Fin d → ℂ) := (ρC).asModuleEquiv.symm.nontrivial
  have hd : 0 < d := by
    simpa only [Module.finrank_fin_fun] using (Module.finrank_pos (R := ℂ) (M := Fin d → ℂ))
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hout := representative_not_mem C hBN hroot hgeo longest J hJ ρ q hq hproduct pin
  obtain ⟨cK, hcK, hmap, hquadK⟩ := CarterCoefficientQuadraticDescentR16.scalar_and_quadratic_descend
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (split).disjoint (split).product ρ (n) (hn) S.val hS hout t.2 hparameter t.1 hc
    (by
      let E := (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right (split).disjoint (split).product ρC (n) (hn)
        (CoinducedTransportBaseChangeR13.operator (F := ℂ) S.val)
        (CarterCoefficientBaseChangeR16.mapped_covariance (C.levi J) ρ (n) (hn) S.val hS)).toLinearMap
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      funext x
      have hv := congrArg (fun F => (F f).val x) hquad
      change t.1 • (E (t.1 • E f)).val x =
        ((t.2 : ℂ) - 1) • (t.1 • (E f).val x) + (t.2 : ℂ) • f.val x at hv ⊢
      exact hv)
  refine ⟨S, hS, cK, hcK, t.2, hparameter, ?_⟩
  let E := ambient C hBN hroot hgeo longest J hJ ρ q hq S hS
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  have hv := congrArg (fun F => (F f).val x) hquadK
  change cK • (E (cK • E f)).val x =
    ((t.2 : K) - 1) • (cK • (E f).val x) + (t.2 : K) • f.val x at hv ⊢
  exact hv

end Feit.CarterExtremePositiveNormalizationOverR17
