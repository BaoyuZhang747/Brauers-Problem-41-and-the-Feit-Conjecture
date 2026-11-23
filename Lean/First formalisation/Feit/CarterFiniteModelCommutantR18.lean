import Feit.CarterCoefficientCommutantBaseChangeR18
import Feit.CarterFiniteModelGeneratorComparisonR18

/-! Each operator already chosen on the ONE whole-Xi model is an actual
self-intertwiner. The SAME natural commutant comparison carries it to any
given original intrinsic normalized generator, preserving its parameter. -/
noncomputable section
open scoped TensorProduct Classical
open Representation
namespace Feit.CarterFiniteModelCommutantR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterCoefficientIntertwinerR15
open CarterGammaCanonicalReflectionR17 CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13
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

local notation "M" => model phi (C.levi J) n0 rho Xi hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (M)
local notation "rhoK" => lower phi (C.levi J) n0 rho Xi hext hirr hB
local notation "rhoC" => coordinateScalarExtension (algebraMap K ℂ) (rhoK)
local notation "e" => Representation.Equiv.symm
  (lowerComparison phi (C.levi J) n0 rho Xi hext hirr hB)
local notation "split" => hgeo.full b J hJ
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (split)))
local notation "RC" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (split)))
local notation "CPK" => Representation.coindV (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (split)))
local notation "E" => CarterFiniteModelGeneratorComparisonR18.comparison
  C J phi n0 rho Xi hext hirr hB hgeo hJ

def comparison :
    ℂ ⊗[K] IntertwiningMap (RK) (RK) ≃ₐ[ℂ] IntertwiningMap (RC) (RC) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (split).normal
  exact CarterCoefficientCommutantBaseChangeR18.comparison
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (split).disjoint (split).product (rhoK) rho (e)

theorem comparison_one_tmul_toLinearMap (T : IntertwiningMap (RK) (RK)) :
    (comparison C J phi n0 rho Xi hext hirr hB hgeo hJ (1 ⊗ₜ[K] T)).toLinearMap =
      (E).conj (T.toLinearMap.baseChange ℂ) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (split).normal
  exact CarterCoefficientCommutantBaseChangeR18.comparison_one_tmul_toLinearMap
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (split).disjoint (split).product (rhoK) rho (e) T

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (longest : SubsystemLongestChoices C) (hproduct : ReducedWordProduct C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho)

local notation "hqK" => CarterFiniteModelGammaR18.mapped_mem
  C J phi n0 rho Xi hext hirr hB hgeo longest q hq
local notation "wK" => chosenWeyl C hBN hroot hgeo longest J (rhoC) q (hqK)
local notation "w" => chosenWeyl C hBN hroot hgeo longest J rho q hq
local notation "hnK" => CarterSourceFieldCharacterR15.representative_normalizes
  C hBN hroot J (wK) (And.left (chosen_pair C hBN hroot hgeo longest J (rhoC) q (hqK)))
local notation "ND" => CarterFiniteModelExtremeDataR18.NormalizationData
  C J phi n0 rho Xi hext hirr hB hgeo hJ

include hproduct pin in
theorem exists_matching_intertwiner (t : ND)
    (ht : CarterFiniteModelExtremeDataR18.Valid
      C J phi n0 rho Xi hext hirr hB hBN hroot hgeo longest hJ q hq t)
    (A : IntertwiningMap (RC) (RC))
    (hA : A ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b J) (MonoidHom.comp rho (LeviSplit.projection (split)))
      (C.representative (w)))
    (parameter : ℚ) (hparameter : 1 < parameter)
    (hquadA : A.toLinearMap * A.toLinearMap =
      ((parameter : ℂ) - 1) • A.toLinearMap + (parameter : ℂ) • 1) :
    ∃ B : IntertwiningMap (RK) (RK),
      B.toLinearMap = t.2.2.2 ∧
      comparison C J phi n0 rho Xi hext hirr hB hgeo hJ (1 ⊗ₜ[K] B) = A ∧
      t.2.2.1 = parameter := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (split).normal
  obtain ⟨hw, hS, hc, hp, heq, hquad, hfixed⟩ := ht
  let B₀ : IntertwiningMap (RK) (RK) := coefficientThetaMap
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (split).disjoint (split).product (rhoK) (C.representative (wK)) (hnK) t.1.val hS
  let B : IntertwiningMap (RK) (RK) := t.2.1 • B₀
  have hBT : B.toLinearMap = t.2.2.2 := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    have hv := congrArg (fun F : Module.End K CPK => (F f).val x) heq
    change (t.2.2.2 f).val x = t.2.1 • (B₀ f).val x at hv
    exact hv.symm
  have hm := CarterFiniteModelGeneratorComparisonR18.valid_matches
    C J phi n0 rho Xi hext hirr hB hgeo hJ hBN hroot longest hproduct pin
    q hq t ⟨hw, hS, hc, hp, heq, hquad, hfixed⟩ A hA parameter hparameter hquadA
  refine ⟨B, hBT, ?_, hm.2⟩
  apply IntertwiningMap.ext
  calc
    _ = (E).conj (B.toLinearMap.baseChange ℂ) :=
      comparison_one_tmul_toLinearMap C J phi n0 rho Xi hext hirr hB hgeo hJ B
    _ = (E).conj (t.2.2.2.baseChange ℂ) :=
      congrArg (fun F : Module.End K CPK => (E).conj (F.baseChange ℂ)) hBT
    _ = A.toLinearMap := hm.1

end Feit.CarterFiniteModelCommutantR18
