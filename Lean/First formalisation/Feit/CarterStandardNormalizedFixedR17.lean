import Feit.CarterPositiveNormalizationOverR16
import Feit.CarterNormalizedCoefficientFixedR17

/-! One normalization of the original standard-wall operator is fixed by every
pointwise coefficient return from the same lower representation. The unit and
normalizing scalar are chosen before all coefficient automorphisms. -/
noncomputable section
open scoped Classical
namespace Feit.CarterStandardNormalizedFixedR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterCoefficientIntertwinerR15
open CarterPositiveNormalizationOverR16 ParabolicLeviProjectionR13
open CoinducedSemilinearReturnR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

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


variable (hproduct : ReducedWordProduct C) {k : Type*} [Field k] [Fintype k]
  (pin : SplitFieldPinning C k)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) longest)
  (ha : a ∈ b.support) (haJ : a ∉ J)
  (hcusp : Cuspidal C J (coordinateScalarExtension (algebraMap K ℂ) ρ))
  (hunequal : unequalRankOneDegrees C hgeo b J a hK (coordinateScalarExtension (algebraMap K ℂ) ρ))


local notation "CP" => Representation.coindV (Subgroup.subtype (C.parabolic b J)) (ρ.comp (LeviSplit.projection (split)))

include hproduct pin htwo ha haJ hcusp hunequal in
theorem exists_normalized_fixed :
    ∃ S : (Module.End K (Fin d → K))ˣ,
    ∃ hS : ∀ (l : C.levi J) (v : Fin d → K), (S : Module.End K (Fin d → K))
      (ρ (inverseLeviAction (C.levi J) n hn l) v) = ρ l ((S : Module.End K (Fin d → K)) v),
    ∃ χ ψ : Irr (C.levi (insert a J)), χ.degree < ψ.degree ∧
      rankOneCharacter C hgeo b J a hK ρC = (fun g => χ g + ψ g) ∧
      ∃ cK : K, cK ≠ 0 ∧ (1 : ℚ) < (ψ.degree : ℚ) / (χ.degree : ℚ) ∧
        (cK • ambient C hBN hroot hgeo longest J a hK ρ hpair S hS) ^ 2 =
          ((ψ.degree : K) / (χ.degree : K) - 1) •
            (cK • ambient C hBN hroot hgeo longest J a hK ρ hpair S hS) +
          ((ψ.degree : K) / (χ.degree : K)) • 1 ∧
        ∀ (γ : K ≃+* K) (A : (Fin d → K) ≃ₛₗ[RingHomClass.toRingHom γ] (Fin d → K)),
          (∀ (l : C.levi J) (v : Fin d → K), A (ρ l v) = ρ l (A v)) →
          ∀ E : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP,
            (∀ f : CP, (E f).val = pointwise γ A f.val) →
            ∀ f : CP,
              E ((cK • ambient C hBN hroot hgeo longest J a hK ρ hpair S hS) f) =
                (cK • ambient C hBN hroot hgeo longest J a hK ρ hpair S hS) (E f) := by
  obtain ⟨S, hS, χ, ψ, hdeg, hchar, cK, hcK, hq, hquad⟩ :=
    CarterPositiveNormalizationOverR16.exists_positive_normalization
      C hBN hroot hgeo longest J a hK ρ hpair hproduct pin htwo ha haJ hcusp hunequal
  refine ⟨S, hS, χ, ψ, hdeg, hchar, cK, hcK, hq, hquad, ?_⟩
  intro γ A hA E hE f
  have hout : n ∉ C.parabolic b J :=
    CarterStableWallOutsideParabolicR16.representative_not_mem
      C hBN hproduct hroot (standardGeometry C hgeo) pin longest J hJ a ha haJ hpair.1
  letI : Nontrivial (ρC).asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.levi J)) (ρC).asModule
  letI : Nontrivial (Fin d → ℂ) := (ρC).asModuleEquiv.symm.nontrivial
  have hd : 0 < d := by
    simpa only [Module.finrank_fin_fun] using (Module.finrank_pos (R := ℂ) (M := Fin d → ℂ))
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (split).normal
  let B := (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (split).disjoint (split).product ρ n hn S.val hS).toLinearMap
  have hquadratic : (cK • B) ^ 2 =
      (((((ψ.degree : ℚ) / (χ.degree : ℚ)) : ℚ) : K) - 1) • (cK • B) +
      ((((ψ.degree : ℚ) / (χ.degree : ℚ)) : ℚ) : K) • 1 := by
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    funext x
    have hv := congrArg (fun F => (F g).val x) hquad
    change cK • (B (cK • B g)).val x =
      ((ψ.degree : K) / (χ.degree : K) - 1) • (cK • (B g).val x) +
      ((ψ.degree : K) / (χ.degree : K)) • g.val x at hv
    change cK • (B (cK • B g)).val x =
      (((((ψ.degree : ℚ) / (χ.degree : ℚ)) : ℚ) : K) - 1) • (cK • (B g).val x) +
      ((((ψ.degree : ℚ) / (χ.degree : ℚ)) : ℚ) : K) • g.val x
    simpa only [Rat.cast_div, Rat.cast_natCast] using hv
  exact CarterNormalizedCoefficientFixedR17.normalized_fixed_of_value
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (split).disjoint (split).product ρ n hn S hS γ A hA hout cK hcK
    ((ψ.degree : ℚ) / (χ.degree : ℚ)) hq hquadratic E hE f

end Feit.CarterStandardNormalizedFixedR17
