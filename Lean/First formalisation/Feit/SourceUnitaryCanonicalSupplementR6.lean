import Feit.OrdinarySourceUnitarySupplementR6
import Feit.OrdinaryUnitarySupplementCoordinatesR6
import Feit.OrdinaryUniformAmbientCoordinatesR6

/-! Full actual selected-character supplement in the same canonical SU
coordinates as the literal source fields and selector. Original total1,
Above and selection are transported by the proved fixed Hermitian square
and the actual U1/eta equivalence. No supplement or character comparison
is assumed. Original lambda/psi/e and the old exact KL hypotheses remain. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryCanonicalSupplementR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 FiniteUnitaryEigenKernelProfilesR3
open OrdinaryUniformRootCosetR6 OrdinaryUnitarySupplementCoordinatesR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SelectorStabilizerGeometryR2 SelectorAutomorphismGeometryR2
open CenteredUnipotentCharacterValuesR2

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : UnitaryCharacterFormulaInput h hbasis hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

local instance (n : ℕ) : Finite (standardGU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance {S : Type} [Fintype S] [DecidableEq S] (d : S → ℕ) :
    Finite (SourceUnitaryStaircaseIsotypicR3.Ambient F K hquad d) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

section Uniform
open OrdinaryUniformSelectorCoordinatesR6
open OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
variable (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (hsep : UnitaryFormulaInjectivityInput h hbasis hJordan)
  (theta : Irr (standardSU F K hquad (rank k a)))
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad (rank k a))]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a))]
  (hn : 3 ≤ rank k a)

include hsep hKL hn in
theorem uniform_innerProduct
    (htotal : characterInnerProduct (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
      ((unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) ∘ toGU F K hquad (rank k a) ∘ (unitaryUpper F K hquad k a).subtype) = 1)
    (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a)) theta (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)))
    (hselect : characterInnerProduct (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
      ((theta : _ → ℂ) ∘ (unitaryUpper F K hquad k a).subtype) = 1) :
    InnerProduct (automorphisms theta) (lowerAutomorphisms theta (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p)) := by
  let rho := unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)
  let theta0 := VirtualFiberProduct.pullbackIrr (OrdinaryUniformBetaCoordinatesR6.unitaryAmbientEquiv F K hquad k a) theta
  letI : Group.IsPerfect (standardSU F K hquad (∑ s, (uniformLengths k a) s)) := by
    rw [OrdinaryUniformSelectorCoordinatesR6.sum_lengths_rank k a]
    infer_instance
  letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient
      F K hquad (∑ s, (uniformLengths k a) s)) := by
    rw [OrdinaryUniformSelectorCoordinatesR6.sum_lengths_rank k a]
    infer_instance
  have hn0 : 3 ≤ ∑ s, (uniformLengths k a) s := by rwa [OrdinaryUniformSelectorCoordinatesR6.sum_lengths_rank k a]
  have ht0 : characterInnerProduct
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p :
        SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a) → ℂ)
      ((OrdinarySourceUnitaryInertiaR6.uniformRho h hbasis hJordan hGU F K L hquad e p ψ k hkp lam a ha hstable) ∘
        CenteredUnitaryUnipotentGenerationR3.specialUnitaryInclusion F K hquad (uniformLengths k a) ∘
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a)).subtype) = 1 := by
    have hp := pairing_subgroupEquiv (OrdinaryUniformBetaCoordinatesR6.unitaryAmbientEquiv F K hquad k a) _ _ _ _ (OrdinaryUniformBetaCoordinatesR6.unitaryUpperEquiv F K hquad k a) (OrdinaryUniformBetaCoordinatesR6.unitaryUpperEquiv_val F K hquad k a) (OrdinaryUniformBetaCoordinatesR6.unitaryEta_original F K hquad k a p)
      (fun x => rho (toGU F K hquad (rank k a) x))
    simpa only [OrdinarySourceUnitaryInertiaR6.uniformRho, Function.comp_def, Subgroup.subtype_apply,
      VirtualFiberProduct.pullbackIrr_apply, OrdinaryUniformAmbientCoordinatesR6.unitary_ambient_square F K hquad k a, rho] using hp.trans htotal
  have hs0 : characterInnerProduct
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p :
        SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a) → ℂ)
      ((theta0 : _ → ℂ) ∘ (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a)).subtype) = 1 := by
    simpa only [theta0, Function.comp_def, Subgroup.subtype_apply, VirtualFiberProduct.pullbackIrr_apply] using
      (pairing_subgroupEquiv (OrdinaryUniformBetaCoordinatesR6.unitaryAmbientEquiv F K hquad k a) _ _ _ _ (OrdinaryUniformBetaCoordinatesR6.unitaryUpperEquiv F K hquad k a) (OrdinaryUniformBetaCoordinatesR6.unitaryUpperEquiv_val F K hquad k a) (OrdinaryUniformBetaCoordinatesR6.unitaryEta_original F K hquad k a p) (theta : _ → ℂ)).trans hselect
  have hA0 : Irr.LiesAbove
      (CenteredUnitaryUnipotentGenerationR3.specialUnitaryInclusion F K hquad (uniformLengths k a)) theta0
      (OrdinarySourceUnitaryInertiaR6.uniformRho h hbasis hJordan hGU F K L hquad e p ψ k hkp lam a ha hstable) :=
    (OrdinaryConstituentCountTransportR6.liesAbove_of_square (OrdinaryUniformBetaCoordinatesR6.unitaryAmbientEquiv F K hquad k a)
      (SourceSingleStringFullGreenR6.unitaryAmbientEquiv F K hquad (uniformLengths k a) (rank k a) (OrdinaryUniformSelectorCoordinatesR6.sum_lengths_rank k a))
      _ _ (OrdinaryUniformAmbientCoordinatesR6.unitary_ambient_square F K hquad k a) theta rho).mpr hAbove
  have he0 : Irr.LiesAbove (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a)).subtype
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p) theta0 := by
    change _ ≠ 0
    rw [hs0]
    exact one_ne_zero
  have hprod := OrdinarySourceUnitarySupplementR6.uniform_character_innerProduct
    h hbasis hJordan hGU F K L hquad e p ψ k hkp lam a ha hstable hsep theta0 hKL hn0 ht0 hA0 he0
  exact full_innerProduct_subgroupEquiv (OrdinaryUniformBetaCoordinatesR6.unitaryAmbientEquiv F K hquad k a) _ _ _ _ (OrdinaryUniformBetaCoordinatesR6.unitaryUpperEquiv F K hquad k a) (OrdinaryUniformBetaCoordinatesR6.unitaryUpperEquiv_val F K hquad k a) (OrdinaryUniformBetaCoordinatesR6.unitaryEta_original F K hquad k a p)
    theta0 theta (fun x => VirtualFiberProduct.pullbackIrr_apply _ theta x) hprod
end Uniform

section Unequal
open OrdinaryUnequalSelectorCoordinatesR6
open FiniteSourceTwoColourTorusR6 SourcePacketTwoColourR6
variable (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (hsep : UnitaryFormulaInjectivityInput h hbasis hJordan)
  (theta : Irr (standardSU F K hquad (rank k a b)))
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad (rank k a b))]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a b))]
  (hn : 3 ≤ rank k a b)

include hsep hKL hn in
theorem unequal_innerProduct
    (htotal : characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
      ((unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘ toGU F K hquad (rank k a b) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1)
    (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a b)) theta (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)))
    (hselect : characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
      ((theta : _ → ℂ) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1) :
    InnerProduct (automorphisms theta) (lowerAutomorphisms theta (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p)) := by
  let rho := unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)
  let theta0 := VirtualFiberProduct.pullbackIrr (unequalAmbientEquiv F K hquad k a b hab) theta
  letI : Group.IsPerfect (standardSU F K hquad (∑ s, (OrdinaryUnequalLengthsR6.lengths k a b) s)) := by
    rw [OrdinaryUnequalLengthsR6.sum_lengths_rank k a b hab.le]
    infer_instance
  letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient
      F K hquad (∑ s, (OrdinaryUnequalLengthsR6.lengths k a b) s)) := by
    rw [OrdinaryUnequalLengthsR6.sum_lengths_rank k a b hab.le]
    infer_instance
  have hn0 : 3 ≤ ∑ s, (OrdinaryUnequalLengthsR6.lengths k a b) s := by rwa [OrdinaryUnequalLengthsR6.sum_lengths_rank k a b hab.le]
  have ht0 : characterInnerProduct
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (OrdinaryUnequalLengthsR6.lengths k a b) p :
        SourceUnitaryStaircaseIsotypicR3.upper F K hquad (OrdinaryUnequalLengthsR6.lengths k a b) → ℂ)
      ((OrdinarySourceUnitaryInertiaR6.unequalRho h hbasis hJordan hGU F K L hquad e p ψ k h2kp lam a b ha hb hab hstable) ∘
        CenteredUnitaryUnipotentGenerationR3.specialUnitaryInclusion F K hquad (OrdinaryUnequalLengthsR6.lengths k a b) ∘
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)).subtype) = 1 := by
    have hp := pairing_subgroupEquiv (unequalAmbientEquiv F K hquad k a b hab) _ _ _ _ (unequalUpperEquiv F K hquad k a b hab) (unequalUpperEquiv_val F K hquad k a b hab) (unequalEta_original F K hquad k a b hab p)
      (fun x => rho (toGU F K hquad (rank k a b) x))
    simpa only [OrdinarySourceUnitaryInertiaR6.unequalRho, Function.comp_def, Subgroup.subtype_apply,
      VirtualFiberProduct.pullbackIrr_apply, unequal_ambient_square F K hquad k a b hab, rho] using hp.trans htotal
  have hs0 : characterInnerProduct
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (OrdinaryUnequalLengthsR6.lengths k a b) p :
        SourceUnitaryStaircaseIsotypicR3.upper F K hquad (OrdinaryUnequalLengthsR6.lengths k a b) → ℂ)
      ((theta0 : _ → ℂ) ∘ (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)).subtype) = 1 := by
    simpa only [theta0, Function.comp_def, Subgroup.subtype_apply, VirtualFiberProduct.pullbackIrr_apply] using
      (pairing_subgroupEquiv (unequalAmbientEquiv F K hquad k a b hab) _ _ _ _ (unequalUpperEquiv F K hquad k a b hab) (unequalUpperEquiv_val F K hquad k a b hab) (unequalEta_original F K hquad k a b hab p) (theta : _ → ℂ)).trans hselect
  have hA0 : Irr.LiesAbove
      (CenteredUnitaryUnipotentGenerationR3.specialUnitaryInclusion F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)) theta0
      (OrdinarySourceUnitaryInertiaR6.unequalRho h hbasis hJordan hGU F K L hquad e p ψ k h2kp lam a b ha hb hab hstable) :=
    (OrdinaryConstituentCountTransportR6.liesAbove_of_square (unequalAmbientEquiv F K hquad k a b hab)
      (SourceSingleStringFullGreenR6.unitaryAmbientEquiv F K hquad (OrdinaryUnequalLengthsR6.lengths k a b) (rank k a b) (OrdinaryUnequalLengthsR6.sum_lengths_rank k a b hab.le))
      _ _ (unequal_ambient_square F K hquad k a b hab) theta rho).mpr hAbove
  have he0 : Irr.LiesAbove (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)).subtype
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (OrdinaryUnequalLengthsR6.lengths k a b) p) theta0 := by
    change _ ≠ 0
    rw [hs0]
    exact one_ne_zero
  have hprod := OrdinarySourceUnitarySupplementR6.unequal_character_innerProduct
    h hbasis hJordan hGU F K L hquad e p ψ k h2kp lam a b ha hb hab hstable hsep theta0 hKL hn0 ht0 hA0 he0
  exact full_innerProduct_subgroupEquiv (unequalAmbientEquiv F K hquad k a b hab) _ _ _ _ (unequalUpperEquiv F K hquad k a b hab) (unequalUpperEquiv_val F K hquad k a b hab) (unequalEta_original F K hquad k a b hab p)
    theta0 theta (fun x => VirtualFiberProduct.pullbackIrr_apply _ theta x) hprod
end Unequal

end Feit.SourceUnitaryCanonicalSupplementR6
