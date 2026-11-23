import Feit.FiniteGroupHCAveragingR6
import Feit.MarkedUnitaryRetainedLiftR6
import Feit.GreenAllRankCharactersR6
import Feit.OrdinaryExternalProductIrrR6

/-! Ordinary HC averaging on the actual standard GU parabolic, valued on
its literal rational GL_l(K) x GU_v factor group. The projection and section
are constructed from the checked matrix Levi maps. The isotropic-line
specialization uses the existing canonical unipotent characters at every
rank, including the actual trivial GU_0 factor. No hook rule, Jordan map,
Deligne--Lusztig identification, or new published input is asserted. -/

noncomputable section
namespace Feit.MarkedUnitaryStandardHCR6
open CenteredStandardUnitaryGroupR3 MarkedUnitaryLeviFactorsR6
open MarkedUnitaryParabolicSupplementR6 MarkedUnitaryRetainedLiftR6
open MarkedUnitaryParabolicProjectionR6

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (l v : ℕ)

abbrev Factors := (Matrix (Fin l) (Fin l) K)ˣ × standardGU F K hquad v

local instance finiteAmbient (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance finiteFactors : Finite (Factors F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def factorsProjection : standardParabolic F K hquad l v →* Factors F K hquad l v :=
  (leviEquiv F K hquad l v).toMonoidHom.comp (standardProjection F K hquad l v)

def factorsSection : Factors F K hquad l v →* standardParabolic F K hquad l v :=
  (standardToFlag F K hquad l v).symm.toMonoidHom.comp
    ((leviInclusion F K hquad l v).comp (leviEquiv F K hquad l v).symm.toMonoidHom)

theorem projection_section (x : Factors F K hquad l v) :
    factorsProjection F K hquad l v (factorsSection F K hquad l v x) = x := by
  change leviEquiv F K hquad l v
    (leviProjection F K hquad l v
      (standardToFlag F K hquad l v
        ((standardToFlag F K hquad l v).symm
          (leviInclusion F K hquad l v ((leviEquiv F K hquad l v).symm x))))) = x
  rw [MulEquiv.apply_symm_apply, leviProjection_inclusion, MulEquiv.apply_symm_apply]

theorem factorsProjection_surjective :
    Function.Surjective (factorsProjection F K hquad l v) :=
  Function.RightInverse.surjective (projection_section F K hquad l v)

theorem factorsProjection_first (g : standardParabolic F K hquad l v) :
    (factorsProjection F K hquad l v g).1 =
      firstFactor F K hquad l v (standardProjection F K hquad l v g) := rfl

theorem factorsProjection_middle (g : standardParabolic F K hquad l v) :
    (factorsProjection F K hquad l v g).2 =
      middleFactor F K hquad l v (standardProjection F K hquad l v g) := rfl

def restriction (f : standardGU F K hquad (2*l+v) → ℂ) : Factors F K hquad l v → ℂ :=
  FiniteGroupHCAveragingR6.restriction (standardParabolic F K hquad l v)
    (factorsProjection F K hquad l v) (factorsSection F K hquad l v) f

theorem restriction_irr_conjugate (rho : Irr (standardGU F K hquad (2*l+v)))
    (a x : Factors F K hquad l v) :
    restriction F K hquad l v rho (a*x*a⁻¹) = restriction F K hquad l v rho x :=
  FiniteGroupHCAveragingR6.restriction_irr_conj _ _ _ rho a x

theorem induced_pairing (rho : Irr (standardGU F K hquad (2*l+v)))
    (eta : Irr (Factors F K hquad l v)) :
    characterInnerProduct rho (inducedCharacterFunction (standardParabolic F K hquad l v)
      (fun q => eta (factorsProjection F K hquad l v q))) =
      characterInnerProduct (restriction F K hquad l v rho) eta :=
  FiniteGroupHCAveragingR6.induced_pairing _ _ _ (projection_section F K hquad l v) rho eta

section UnipotentLine
open PartitionJordanStringsR3

variable (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (e : K →ₐ[F] L)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)

def lineUnipotentRestriction (lam : PartitionOf (2*1+v)) : Factors F K hquad 1 v → ℂ :=
  restriction F K hquad 1 v
    (GreenAllRankCharactersR6.unitaryUnipotent h hb hJordan hGU F K L hquad e (2*1+v) lam)

def lineUnipotentFactor (mu : PartitionOf v) : Irr (Factors F K hquad 1 v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact OrdinaryExternalProductIrrR6.product
    (RankZeroCharacterFactorsR6.trivialCharacter (Matrix (Fin 1) (Fin 1) K)ˣ)
    (GreenAllRankCharactersR6.unitaryUnipotent h hb hJordan hGU F K L hquad e v mu)

theorem lineUnipotentFactor_apply (mu : PartitionOf v) (x : Factors F K hquad 1 v) :
    lineUnipotentFactor F K hquad v L e h hb hJordan hGU mu x =
      GreenAllRankCharactersR6.unitaryUnipotent h hb hJordan hGU F K L hquad e v mu x.2 := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  rw [lineUnipotentFactor, OrdinaryExternalProductIrrR6.product_apply,
    RankZeroCharacterFactorsR6.trivialCharacter_apply, one_mul]

theorem lineUnipotentFactor_zero (mu : PartitionOf 0) (x : Factors F K hquad 1 0) :
    lineUnipotentFactor F K hquad 0 L e h hb hJordan hGU mu x = 1 := by
  rw [lineUnipotentFactor_apply, GreenAllRankCharactersR6.unitaryUnipotent_zero_apply]

theorem lineUnipotent_induced_pairing (lam : PartitionOf (2*1+v)) (mu : PartitionOf v) :
    characterInnerProduct
      (GreenAllRankCharactersR6.unitaryUnipotent h hb hJordan hGU F K L hquad e (2*1+v) lam)
      (inducedCharacterFunction (standardParabolic F K hquad 1 v)
        (fun q => lineUnipotentFactor F K hquad v L e h hb hJordan hGU mu
          (factorsProjection F K hquad 1 v q))) =
      characterInnerProduct (lineUnipotentRestriction F K hquad v L e h hb hJordan hGU lam)
        (lineUnipotentFactor F K hquad v L e h hb hJordan hGU mu) :=
  induced_pairing F K hquad 1 v _ _

end UnipotentLine
end Feit.MarkedUnitaryStandardHCR6
