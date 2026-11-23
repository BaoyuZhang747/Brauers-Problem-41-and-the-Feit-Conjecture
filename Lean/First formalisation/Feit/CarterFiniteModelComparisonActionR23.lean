import Feit.CarterFiniteModelGeneratorComparisonR18
import Feit.CarterCoefficientComparisonActionR18
import Feit.CyclicComplexNormalPowerScalarR23

/-! The original whole-Xi comparison is the SAME linear map in an actual
representation equivalence. Its composite through the fixed constituent
range intertwines the original normal action without a matching premise. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelComparisonActionR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicLiftFiniteCyclotomicModelR16 ParabolicLeviProjectionR13
open CyclicLiftQuotientR14 (carrier)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (J : Finset I) (phi : MulAut G) (n0 : G) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Xi : Representation ℂ (carrier phi (C.levi J) n0) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (CyclicLiftSourceTransportR14.lowerHom phi (C.levi J) n0 l) = rho l)
  (hirr : Representation.IsIrreducible rho)
  (hB : BrauerRealisationInput (carrier phi (C.levi J) n0))
  (hgeo : LeviGeometry C) (hJ : J ⊆ b.support)

local notation "K" => FiniteCyclotomicRealisation.field
  (model phi (C.levi J) n0 rho Xi hext hirr hB)
local notation "rhoK" => lower phi (C.levi J) n0 rho Xi hext hirr hB
local notation "e" => Representation.Equiv.symm
  (lowerComparison phi (C.levi J) n0 rho Xi hext hirr hB)
local notation "split" => hgeo.full b J hJ
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (split)))
local notation "RC" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (split)))
local notation "E" => CarterFiniteModelGeneratorComparisonR18.comparison
  C J phi n0 rho Xi hext hirr hB hgeo hJ

def representationEquiv :
    Representation.Equiv (IntegralReduction.baseChange (k := ℂ) (RK)) (RC) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (split).normal
  exact CarterCoefficientComparisonActionR18.representationEquiv
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (split).disjoint (split).product (rhoK) rho (e)

theorem representationEquiv_linear :
    (representationEquiv C J phi n0 rho Xi hext hirr hB hgeo hJ).toLinearEquiv = E := rfl

theorem comparisonMap_intertwines
    {V Vη : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup Vη] [Module ℂ Vη]
    (tau : Representation K G V) (eta : Representation ℂ G Vη)
    (S : Subrepresentation (RK)) (t : Representation.Equiv tau S.toRepresentation)
    (eEta : Representation.Equiv eta (IntegralReduction.baseChange (k := ℂ) tau))
    (g : G) (x : Vη) :
    CyclicComplexGeneratorPowerR23.comparisonMap
      (CyclicComplexComparisonInjectiveR23.rangeMap S.toSubmodule t.toLinearEquiv)
      eEta.toLinearEquiv (E) (eta g x) =
    RC g (CyclicComplexGeneratorPowerR23.comparisonMap
      (CyclicComplexComparisonInjectiveR23.rangeMap S.toSubmodule t.toLinearEquiv)
      eEta.toLinearEquiv (E) x) := by
  have h := CyclicComplexNormalPowerScalarR23.comparisonMap_intertwines
    tau (RK) eta (RC) eEta
    (representationEquiv C J phi n0 rho Xi hext hirr hB hgeo hJ)
    (CyclicComplexComparisonInjectiveR23.rangeMap S.toSubmodule t.toLinearEquiv)
    (CyclicComplexNormalPowerScalarR23.rangeMap_intertwines tau (RK) S t) g x
  simpa only [representationEquiv_linear] using h

end Feit.CarterFiniteModelComparisonActionR23
