import Feit.CarterCoefficientQuadraticDescentR16
import Feit.CarterCoefficientUnitOverR16
import Feit.CarterLocalPositiveQuadraticR16
import Feit.CarterLocalQuadraticTransferR16
import Feit.CarterWallLeviMembershipR16

/-! A stable original standard-wall pair supplies one coefficient unit over K.
Its literal ambient coefficient average has a positive Hecke quadratic after
scaling by an element of that SAME field, derived from complex traces. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPositiveNormalizationOverR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterCoefficientIntertwinerR15
open CarterCoefficientQuadraticDescentR16 ParabolicLeviProjectionR13

variable {K G I X Y : Type*} [Field K] [CharZero K] [Algebra K ℂ]
  [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : StandardLongestChoices C)
  (J : Finset I) (a : I) (hK : insert a J ⊆ b.support) {d : ℕ}
  (ρ : Representation K (C.levi J) (Fin d → K))
  [Representation.IsIrreducible (coordinateScalarExtension (algebraMap K ℂ) ρ)]
  (hpair : pairStabilizes C J (coordinateScalarExtension (algebraMap K ℂ) ρ)
    (standardWall C longest J a))

local notation "ρC" => coordinateScalarExtension (algebraMap K ℂ) ρ
local notation "w" => standardWall C longest J a
local notation "n" => C.representative w
local notation "hJ" => (fun _ hi => hK (Finset.mem_insert_of_mem hi))
local notation "split" => hgeo.full b J hJ
local notation "hn" => CarterPairCoefficientR15.representative_mem_normalizer
  C hBN hroot J ρC w hpair

def ambient (S : (Module.End K (Fin d → K))ˣ)
    (hS : ∀ (l : C.levi J) (v : Fin d → K), (S : Module.End K (Fin d → K))
      (ρ (inverseLeviAction (C.levi J) n hn l) v) = ρ l ((S : Module.End K (Fin d → K)) v)) :
    Module.End K (Representation.coindV (C.parabolic b J).subtype (ρ.comp (split).projection)) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (split).normal
  exact (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (split).disjoint (split).product ρ n hn
    (S : Module.End K (Fin d → K)) hS).toLinearMap

variable (hproduct : ReducedWordProduct C) {k : Type*} [Field k] [Fintype k]
  (pin : SplitFieldPinning C k)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) longest)
  (ha : a ∈ b.support) (haJ : a ∉ J)
  (hcusp : Cuspidal C J (coordinateScalarExtension (algebraMap K ℂ) ρ))
  (hunequal : unequalRankOneDegrees C hgeo b J a hK (coordinateScalarExtension (algebraMap K ℂ) ρ))

include hproduct pin htwo ha haJ hcusp hunequal in
theorem exists_positive_normalization :
    ∃ S : (Module.End K (Fin d → K))ˣ,
    ∃ hS : ∀ (l : C.levi J) (v : Fin d → K), (S : Module.End K (Fin d → K))
      (ρ (inverseLeviAction (C.levi J) n hn l) v) = ρ l ((S : Module.End K (Fin d → K)) v),
    ∃ χ ψ : Irr (C.levi (insert a J)), χ.degree < ψ.degree ∧
      rankOneCharacter C hgeo b J a hK ρC = (fun g => χ g + ψ g) ∧
      ∃ cK : K, cK ≠ 0 ∧ (1 : ℚ) < (ψ.degree : ℚ) / (χ.degree : ℚ) ∧
        (cK • ambient C hBN hroot hgeo longest J a hK ρ hpair S hS) ^ 2 =
          ((ψ.degree : K) / (χ.degree : K) - 1) •
            (cK • ambient C hBN hroot hgeo longest J a hK ρ hpair S hS) +
          ((ψ.degree : K) / (χ.degree : K)) • 1 := by
  obtain ⟨S, hS⟩ := CarterCoefficientUnitOverR16.exists_pair_coefficient_unit
    C hBN hroot (algebraMap K ℂ) J ρ w hpair
  let SC := mappedUnit S
  have hSC : ∀ (l : C.levi J) (v : Fin d → ℂ), (SC : Module.End ℂ (Fin d → ℂ))
      (ρC (inverseLeviAction (C.levi J) n hn l) v) = ρC l ((SC : Module.End ℂ (Fin d → ℂ)) v) :=
    CarterCoefficientBaseChangeR16.mapped_covariance (C.levi J) ρ n hn
      (S : Module.End K (Fin d → K)) hS
  have hnH : n ∈ C.levi (insert a J) :=
    CarterWallLeviMembershipR16.representative_wall_mem_levi
      C hBN hroot pin hproduct (standardGeometry C hgeo) longest J hJ a ha
  obtain ⟨χ, ψ, hdeg, hchar, c, hc, hq, hquad⟩ :=
    CarterLocalPositiveQuadraticR16.exists_positive_rescaling
      C hBN hproduct hroot hgeo pin longest htwo J a hK ha haJ ρC hcusp hpair hunequal hnH SC hSC
  have hchar' : rankOneCharacter C hgeo b J a hK ρC = (fun g => χ g + ψ g) :=
    (CarterLocalCoefficientR16.character C hgeo J a hK ρC).symm.trans hchar
  have hquadA := CarterLocalQuadraticTransferR16.quadratic_transfer
    C hgeo J a hK ρC hBN hroot w hpair hnH SC hSC c
      ((ψ.degree : ℂ) / (χ.degree : ℂ)) (by simpa only [pow_two] using hquad)
  have hout : n ∉ C.parabolic b J :=
    CarterStableWallOutsideParabolicR16.representative_not_mem
      C hBN hproduct hroot (standardGeometry C hgeo) pin longest J hJ a ha haJ hpair.1
  letI : Nontrivial (ρC).asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.levi J)) (ρC).asModule
  letI : Nontrivial (Fin d → ℂ) := (ρC).asModuleEquiv.symm.nontrivial
  have hd : 0 < d := by simpa only [Module.finrank_fin_fun] using (Module.finrank_pos (R := ℂ) (M := Fin d → ℂ))
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (split).normal
  have hquadMapped := hquadA
  unfold CarterLocalQuadraticTransferR16.ambient at hquadMapped
  rw [← pow_two] at hquadMapped
  change (c • (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (split).disjoint (split).product ρC n hn
    (CoinducedTransportBaseChangeR13.operator (F := ℂ) (S : Module.End K (Fin d → K)))
    (CarterCoefficientBaseChangeR16.mapped_covariance (C.levi J) ρ n hn
      (S : Module.End K (Fin d → K)) hS)).toLinearMap) ^ 2 = _ at hquadMapped
  obtain ⟨cK, hcK, _, hquadK⟩ := CarterCoefficientQuadraticDescentR16.scalar_and_quadratic_descend
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (split).disjoint (split).product ρ n hn (S : Module.End K (Fin d → K)) hS hout
    ((ψ.degree : ℚ) / (χ.degree : ℚ)) hq c hc
    (by
      let E := (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right (split).disjoint (split).product ρC n hn
        (CoinducedTransportBaseChangeR13.operator (F := ℂ) (S : Module.End K (Fin d → K)))
        (CarterCoefficientBaseChangeR16.mapped_covariance (C.levi J) ρ n hn
          (S : Module.End K (Fin d → K)) hS)).toLinearMap
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      funext x
      have hv := congrArg (fun F => (F f).val x) hquadMapped
      change c • (E (c • E f)).val x =
        ((ψ.degree : ℂ) / (χ.degree : ℂ) - 1) • (c • (E f).val x) +
        ((ψ.degree : ℂ) / (χ.degree : ℂ)) • f.val x at hv
      change c • (E (c • E f)).val x =
        (((((ψ.degree : ℚ) / (χ.degree : ℚ)) : ℚ) : ℂ) - 1) • (c • (E f).val x) +
        ((((ψ.degree : ℚ) / (χ.degree : ℚ)) : ℚ) : ℂ) • f.val x
      simpa only [Rat.cast_div, Rat.cast_natCast] using hv)
  refine ⟨S, hS, χ, ψ, hdeg, hchar', cK, hcK, hq, ?_⟩
  let E := ambient C hBN hroot hgeo longest J a hK ρ hpair S hS
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  have hv := congrArg (fun F => (F f).val x) hquadK
  change cK • (E (cK • E f)).val x =
    (((((ψ.degree : ℚ) / (χ.degree : ℚ)) : ℚ) : K) - 1) • (cK • (E f).val x) +
    ((((ψ.degree : ℚ) / (χ.degree : ℚ)) : ℚ) : K) • f.val x at hv
  change cK • (E (cK • E f)).val x =
    ((ψ.degree : K) / (χ.degree : K) - 1) • (cK • (E f).val x) +
    ((ψ.degree : K) / (χ.degree : K)) • f.val x
  simpa only [Rat.cast_div, Rat.cast_natCast] using hv

end Feit.CarterPositiveNormalizationOverR16
