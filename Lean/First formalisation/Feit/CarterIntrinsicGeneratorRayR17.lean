import Feit.CarterPositiveSupportUniquenessR16
import Feit.CarterActualWallWeylR17
import Feit.CarterAdmissibleOutsideParabolicR16

/-! Positive normalized original support operators depend only on the actual
Gamma ray. No literal invariance of a chosen set of quotient vectors is used. -/
noncomputable section
open scoped Classical
namespace Feit.CarterIntrinsicGeneratorRayR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterOffGammaRawReverseR15
open ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (hproduct : ReducedWordProduct C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  [Representation.IsIrreducible rho]

include hproduct pin hJ in
theorem positive_generator_eq_of_ray (q r : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hr : r ∈ relativeGamma C hgeo longest J rho)
    (hray : ∃ c : ℚ, 0 < c ∧ r = c • q) :
    let v := chosenWeyl C hBN hroot hgeo longest J rho q hq
    let w := chosenWeyl C hBN hroot hgeo longest J rho r hr
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full b J hJ).normal
    let X₀ := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product rho
    let R := Representation.coind (C.parabolic b J).subtype X₀
    ∀ A B : Representation.IntertwiningMap R R,
      A ∈ CarterCoefficientSupportSpaceR16.supportSpace
        (C.parabolic b J) X₀ (C.representative v) →
      B ∈ CarterCoefficientSupportSpaceR16.supportSpace
        (C.parabolic b J) X₀ (C.representative w) →
      ∀ qa qb : ℚ, 1 < qa → 1 < qb →
      A.toLinearMap * A.toLinearMap = ((qa : ℂ) - 1) • A.toLinearMap +
        (qa : ℂ) • (1 : Module.End ℂ (Representation.coindV (C.parabolic b J).subtype X₀)) →
      B.toLinearMap * B.toLinearMap = ((qb : ℂ) - 1) • B.toLinearMap +
        (qb : ℂ) • (1 : Module.End ℂ (Representation.coindV (C.parabolic b J).subtype X₀)) →
      A = B ∧ qa = qb := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full b J hJ).normal
  let v := chosenWeyl C hBN hroot hgeo longest J rho q hq
  let w := chosenWeyl C hBN hroot hgeo longest J rho r hr
  have hp := chosen_pair C hBN hroot hgeo longest J rho q hq
  have hspan : Submodule.span ℚ {q} = Submodule.span ℚ {r} := by
    obtain ⟨c, hc, rfl⟩ := hray
    exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc.ne') q).symm
  have hw : v = w := CarterGammaWeylCovarianceR17.chosenWeyl_eq_of_span_eq
    C hBN hroot hgeo longest J hJ rho q r hq hr hspan
  have hv : v ≠ 1 := by
    obtain ⟨alpha, ha, hqa⟩ := hq
    subst q
    obtain ⟨haJ, base, hbase, hsquare, hpair, hunequal⟩ := ha
    have he : v = wall C longest base J alpha :=
      CarterActualWallWeylR17.chosenWeyl_eq_wall C hBN hroot hgeo longest J hJ rho
        base alpha ⟨haJ, base, hbase, hsquare, hpair, hunequal⟩ hbase hpair.1 hsquare
    rw [he]
    exact CarterAdmissibleOutsideParabolicR16.wall_ne_one C longest base J alpha hbase haJ
  dsimp only
  intro A B hA hB qa qb ha hb hAq hBq
  exact CarterPositiveSupportUniquenessR16.positive_supported_unique
    C hBN hproduct hroot (standardGeometry C hgeo) pin J hJ rho v hp hv
    A B hA (by simpa only [hw] using hB) qa qb ha hb hAq hBq

end Feit.CarterIntrinsicGeneratorRayR17
