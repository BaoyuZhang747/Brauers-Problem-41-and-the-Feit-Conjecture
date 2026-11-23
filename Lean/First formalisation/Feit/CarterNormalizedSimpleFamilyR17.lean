import Feit.CarterIntrinsicPositiveGeneratorR17
import Feit.CarterGammaSimpleFamilyR17

/-! One actual rational simple-ray family carries intrinsic positive normalized
operators on the SAME original coinduced representation. No coefficient units,
parameters, coherent products or Hecke presentation are supplied as inputs. -/
noncomputable section
open scoped Classical
namespace Feit.CarterNormalizedSimpleFamilyR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterOffGammaRawReverseR15
open CarterCoefficientIntertwinerR15 CarterPairCoefficientR15 ParabolicLeviProjectionR13
open CarterGammaInvariantFormR17 CarterGammaReflectionGenerationR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

private theorem independent_of_supported_nonzero {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) (hproduct : ReducedWordProduct C)
    {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    [Representation.IsIrreducible rho]
    (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho) :
    let v := chosenWeyl C hBN hroot hgeo longest J rho q hq
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full b J hJ).normal
    let X₀ := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product rho
    let R := Representation.coind (C.parabolic b J).subtype X₀
    ∀ A : Representation.IntertwiningMap R R,
      A ∈ CarterCoefficientSupportSpaceR16.supportSpace
        (C.parabolic b J) X₀ (C.representative v) → A ≠ 0 →
      LinearIndependent ℂ ![A.toLinearMap, 1] := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full b J hJ).normal
  let v := chosenWeyl C hBN hroot hgeo longest J rho q hq
  have hp := chosen_pair C hBN hroot hgeo longest J rho q hq
  have hv : v ≠ 1 := by
    obtain ⟨a, ha, hqa⟩ := hq
    subst q
    obtain ⟨haJ, base, hbase, hsquare, hpair, hunequal⟩ := ha
    have hw : v = wall C longest base J a :=
      CarterActualWallWeylR17.chosenWeyl_eq_wall C hBN hroot hgeo longest J hJ rho
        base a ⟨haJ, base, hbase, hsquare, hpair, hunequal⟩ hbase hpair.1 hsquare
    rw [hw]
    exact CarterAdmissibleOutsideParabolicR16.wall_ne_one C longest base J a hbase haJ
  dsimp only
  intro A hA hAn
  obtain ⟨S, hS, _, _, _⟩ := CarterOriginalSupportR16.exists_normalized_nonzero_coefficient
    C hBN hproduct hroot (standardGeometry C hgeo) pin J hJ rho v hp
      (orderOf v) (pow_orderOf_eq_one v)
  let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product rho
    (C.representative v) (representative_mem_normalizer C hBN hroot J rho v hp) S.val hS
  obtain ⟨c, hc⟩ := CarterCoefficientSupportLineR16.exists_scalar_of_support
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product rho (C.representative v)
    (representative_mem_normalizer C hBN hroot J rho v hp) S hS
    (CarterOriginalSupportR16.stable_overlap
      C hBN hproduct hroot (standardGeometry C hgeo) pin J hJ v hp.1) A hA
  have hcn : c ≠ 0 := by
    intro hz
    apply hAn
    simpa only [hz, zero_smul] using hc
  have he : A.toLinearMap = c • E.toLinearMap :=
    congrArg Representation.IntertwiningMap.toLinearMap hc
  rw [he]
  exact CarterOriginalOperatorIndependenceR16.linearIndependent_one
    C hBN hproduct hroot (standardGeometry C hgeo) pin J hJ rho v hp S hS hv c hcn

theorem exists_normalized_family {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ)) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full b J hJ).normal
    let X₀ := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product rho
    let R := Representation.coind (C.parabolic b J).subtype X₀
    ∃ T : Finset (X ⧸ C.rootSpan J),
    ∃ hTall : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho,
      (∀ q ∈ T, q ∈ positiveRelativeGamma C hgeo longest J rho) ∧
      LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)) ∧
      Submodule.span ℚ (T : Set (X ⧸ C.rootSpan J)) = rootSpace C hgeo longest J rho ∧
      (∀ q ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T q) ∧
      (∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q) ∧
      generatorSubgroup C hBN hroot hgeo longest J rho T =
        CarterGammaSimpleFamilyR17.reflectionSubgroup C hBN hroot hgeo longest J rho ∧
      (∀ a ∈ Gamma C hgeo longest J rho, relativeRoot C J a ∈ T →
        ∃ beta : P.Base, insert a J ⊆ beta.support ∧
          ∀ c ∈ Gamma C hgeo longest J rho, beta.IsPos c ↔ b.IsPos c) ∧
      ∃ A : T → Representation.IntertwiningMap R R, ∃ param : T → ℚ,
        ∀ i : T,
          A i ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b J) X₀
            (C.representative (chosenWeyl C hBN hroot hgeo longest J rho i (hTall i i.property))) ∧
          A i ≠ 0 ∧ 1 < param i ∧
          (A i).toLinearMap * (A i).toLinearMap =
            (((param i : ℚ) : ℂ) - 1) • (A i).toLinearMap +
              ((param i : ℚ) : ℂ) • (1 : Module.End ℂ
                (Representation.coindV (C.parabolic b J).subtype X₀)) ∧
          LinearIndependent ℂ ![(A i).toLinearMap, 1] := by
  letI : Representation.IsIrreducible rho := hirr
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full b J hJ).normal
  dsimp only
  obtain ⟨T, hT, hlin, hspan, hgen, hext, hgroup, hadapt⟩ :=
    CarterGammaSimpleFamilyR17.exists_simple_family C hBN hroot hgeo longest J hJ rho
  have hTall : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho := by
    intro q hq
    obtain ⟨a, ha, he⟩ := hT q hq
    exact ⟨a, ha.1, he⟩
  have hex (i : T) := (CarterIntrinsicPositiveGeneratorR17.exists_unique_generator
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    J hJ rho hirr hcusp i (hTall i i.property) (hext i i.property) z hz).exists
  choose g hg using hex
  refine ⟨T, hTall, hT, hlin, hspan, hgen, hext, hgroup, hadapt,
    (fun i => (g i).1), (fun i => (g i).2), ?_⟩
  intro i
  refine ⟨(hg i).1, (hg i).2.1, (hg i).2.2.1, (hg i).2.2.2, ?_⟩
  exact independent_of_supported_nonzero C hBN hroot hgeo longest hproduct pin J hJ rho
    i (hTall i i.property) (g i).1 (hg i).1 (hg i).2.1

end Feit.CarterNormalizedSimpleFamilyR17
