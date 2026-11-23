import Feit.CarterOppositeCompanionProductsR28
import Feit.HeckePositiveParameterUniquenessR16

/-! The original corrected opposition operator commutes with an actual
positive normalized supported generator. The same Xi constructs the companion
equivalence. Two-source support and positive quadratic rigidity prove the
commutation; neither scalar-line compatibility nor nonzero K0 is assumed.
The displayed generator properties still have to be attached to the original
basis when this local result is assembled into whole-commutant stability. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOppositeGeneratorCommutationR28
open Representation CoinductionSupport
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOppositionQuotientR24 CarterOppositionRadicalExchangeR25
open CarterArbitraryMovingThetaR15 CarterAssociatedSourceSupportInputR28
open CarterOppositeAssociatedUnitR28 CarterOppositeCompanionSourceR28
open CarterOppositeFieldSupportR28 CarterOppositeCompanionProductsR28
open CarterOppositeTwoSourceAttachmentR28 CyclicLiftQuotientR14
open CarterOppositeSourceEvenPowerR27

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (longest : StandardLongestChoices C) (hJ : J ⊆ b.support)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : StandardLeviSplits C)
  (hinput : AssociatedSourceSupportInput C hgeo hBN hroot)
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (n : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = opposition C longest J)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) (n : G)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J) (n : G) l) = rho l)
  (t : D.W) (ht : C.imageSimple t J = J)
  (S : Representation.Equiv
    (transportedRho C J J ((C.lift t : D.N) : G)
      (inverse_levi_mem C hBN hroot J J t ht (C.lift t) (C.lift_quotient t)) rho) rho)

local notation "R" => induced C hgeo J hJ rho
local notation "Rphi" => induced C hgeo J hJ (F.fieldRho J rho)
local notation "V" => standardInducedSpace C hgeo J hJ rho
local notation "Vphi" => standardInducedSpace C hgeo J hJ (F.fieldRho J rho)
local notation "D0" => fieldPullback C F J (hgeo.full J hJ) rho
local notation "K0" => rawCorrected C longest J hJ hminus hBN hroot n hn
  F (hgeo.full J hJ) Xi rho hext
local notation "Q" => untwisted C F J (hgeo.full J hJ) rho longest hJ hminus hBN hroot n hn Xi hext

private theorem companion_product_ne_zero
    (A : IntertwiningMap R R)
    (hind : LinearIndependent ℂ ![A.toLinearMap, (1 : Module.End ℂ V)])
    (E : Representation.Equiv Rphi R) : A.comp E.toIntertwiningMap ≠ 0 := by
  have hAnz : A.toLinearMap ≠ 0 := by
    simpa only [Matrix.cons_val_zero] using hind.ne_zero (0 : Fin 2)
  intro hz
  apply hAnz
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := E.surjective x
  have hh := congrArg (fun B : IntertwiningMap Rphi R => B y) hz
  exact hh

private theorem positive_conjugate_commutes
    {V0 : Type*} [AddCommGroup V0] [Module ℂ V0]
    (A : Module.End ℂ V0)
    (hind : LinearIndependent ℂ ![A, (1 : Module.End ℂ V0)])
    (q : ℚ) (hq : 1 < q)
    (hquad : A ^ 2 = ((q : ℂ) - 1) • A + (q : ℂ) • 1)
    (U : V0 ≃ₗ[ℂ] V0) (c : ℂ)
    (hc : ∀ x : V0, U (A x) = c • A (U x)) (x : V0) :
    U (A x) = A (U x) := by
  have hconj : U.conjAlgEquiv ℂ A = c • A := by
    apply LinearMap.ext
    intro y
    change U (A (U.symm y)) = c • A y
    simpa only [U.apply_symm_apply] using hc (U.symm y)
  have hfixed : U.conjAlgEquiv ℂ A = A :=
    (HeckePositiveParameterUniquenessR16.transported_eq
      (U.conjAlgEquiv ℂ).toAlgHom A A hind q q hq hq
      (by simpa only [pow_two] using hquad)
      (by simpa only [pow_two] using hquad) ⟨c, hconj⟩).1
  have hh := LinearMap.congr_fun hfixed (U x)
  change U (A (U.symm (U x))) = A (U x) at hh
  simpa only [U.symm_apply_apply] using hh

include hinput hirr hcusp longest hminus hn in
private theorem companion_scalar
    (A : IntertwiningMap R R)
    (hind : LinearIndependent ℂ ![A.toLinearMap, (1 : Module.End ℂ V)])
    (E : Representation.Equiv Rphi R)
    (hleft : SupportedBetween C hgeo J J hJ hJ (F.fieldRho J rho) rho
      (E.toIntertwiningMap.comp (fieldConjugate C F hgeo J hJ rho A)) (n : G))
    (hright : SupportedBetween C hgeo J J hJ hJ (F.fieldRho J rho) rho
      (A.comp E.toIntertwiningMap) (n : G))
    : ∃ c : ℂ, ∀ x : V, E (D0 (A x)) = c • A (E (D0 x)) := by
  have hB := companion_product_ne_zero (C := C) (F := F) (J := J) (rho := rho)
    (hJ := hJ) (hgeo := hgeo) A hind E
  have hi := fieldRho_irreducible C F J rho hirr
  have hu := fieldRho_cuspidal C F J rho hcusp
  have hopp := opposition_imageSimple C longest J hJ hminus
  obtain ⟨c, hc⟩ := hinput.line J J hJ hJ d d (F.fieldRho J rho) rho hi hu hirr hcusp
    (opposition C longest J) hopp n hn
    (E.toIntertwiningMap.comp (fieldConjugate C F hgeo J hJ rho A))
    (A.comp E.toIntertwiningMap) hleft hright hB
  refine ⟨c, ?_⟩
  intro x
  have hh := congrArg (fun B : IntertwiningMap Rphi R => B (D0 x)) hc
  change E (D0 (A ((D0).symm (D0 x)))) = c • A (E (D0 x)) at hh
  have hback : (D0).symm (D0 x) = x := (D0).symm_apply_apply x
  have htransport := congrArg (fun y : V => E (D0 (A y))) hback
  exact htransport.symm.trans hh

include hinput hirr hcusp longest hminus hn in
private theorem companion_commutes
    (A : IntertwiningMap R R)
    (hind : LinearIndependent ℂ ![A.toLinearMap, (1 : Module.End ℂ V)])
    (q : ℚ) (hq : 1 < q)
    (hquad : A.toLinearMap ^ 2 = ((q : ℂ) - 1) • A.toLinearMap + (q : ℂ) • 1)
    (E : Representation.Equiv Rphi R)
    (hleft : SupportedBetween C hgeo J J hJ hJ (F.fieldRho J rho) rho
      (E.toIntertwiningMap.comp (fieldConjugate C F hgeo J hJ rho A)) (n : G))
    (hright : SupportedBetween C hgeo J J hJ hJ (F.fieldRho J rho) rho
      (A.comp E.toIntertwiningMap) (n : G))
    (f : V) : E (D0 (A f)) = A (E (D0 f)) := by

  obtain ⟨c, hc⟩ := companion_scalar (C := C) (F := F) (J := J) (rho := rho)
    (longest := longest) (hJ := hJ) (hminus := hminus) (hBN := hBN) (hroot := hroot)
    (hgeo := hgeo) (hinput := hinput) (hirr := hirr) (hcusp := hcusp) (n := n) (hn := hn)
    A hind E hleft hright
  let U : V ≃ₗ[ℂ] V := (D0).toLinearEquiv.trans E.toLinearEquiv
  exact positive_conjugate_commutes A.toLinearMap hind q hq hquad U c hc f

include hinput hirr hcusp in
private theorem raw_factorization
    (A : IntertwiningMap R R)
    (hind : LinearIndependent ℂ ![A.toLinearMap, (1 : Module.End ℂ V)])
    (E : Representation.Equiv Rphi R)
    (hright : SupportedBetween C hgeo J J hJ hJ (F.fieldRho J rho) rho
      (A.comp E.toIntertwiningMap) (n : G)) :
    ∃ c0 : ℂ, ∀ x : V, K0 x = c0 • A (E (D0 x)) := by
  have hB := companion_product_ne_zero (C := C) (F := F) (J := J) (rho := rho)
    (hJ := hJ) (hgeo := hgeo) A hind E
  have hi := fieldRho_irreducible C F J rho hirr
  have hu := fieldRho_cuspidal C F J rho hcusp
  have hopp := opposition_imageSimple C longest J hJ hminus
  have hQ : SupportedBetween C hgeo J J hJ hJ (F.fieldRho J rho) rho Q (n : G) := by
    intro v x hx
    exact untwisted_supportedUnit_eq_zero C F J (hgeo.full J hJ) rho
      longest hJ hminus hBN hroot n hn Xi hext v x hx
  obtain ⟨c0, hc0⟩ := hinput.line J J hJ hJ d d (F.fieldRho J rho) rho hi hu hirr hcusp
    (opposition C longest J) hopp n hn Q (A.comp E.toIntertwiningMap) hQ hright hB
  refine ⟨c0, ?_⟩
  intro x
  have hh := congrArg (fun B : IntertwiningMap Rphi R => B (D0 x)) hc0
  change Q (D0 x) = c0 • A (E (D0 x)) at hh
  exact (untwisted_factorization C F J (hgeo.full J hJ) rho
    longest hJ hminus hBN hroot n hn Xi hext x).symm.trans hh

include hinput hirr hcusp ht S in
theorem rawCorrected_commutes
    (A : IntertwiningMap R R)
    (hA : SupportedBetween C hgeo J J hJ hJ rho rho A (C.representative t))
    (hind : LinearIndependent ℂ ![A.toLinearMap, (1 : Module.End ℂ V)])
    (q : ℚ) (hq : 1 < q)
    (hquad : A.toLinearMap ^ 2 = ((q : ℂ) - 1) • A.toLinearMap + (q : ℂ) • 1)
    (f : V) : K0 (A f) = A (K0 f) := by

  obtain ⟨E, hE⟩ := exists_companion_supported_equiv
    C F J rho longest hJ hminus hBN hroot n hn Xi hext t ht S hgeo hinput hirr hcusp
  obtain ⟨hleft, hright⟩ := both_products_supported C hgeo J hJ rho longest hminus t ht
    F hBN hroot hinput hirr hcusp n hn A hA E hE
  have hU := companion_commutes (C := C) (F := F) (J := J) (rho := rho)
    (longest := longest) (hJ := hJ) (hminus := hminus) (hBN := hBN) (hroot := hroot)
    (hgeo := hgeo) (hinput := hinput) (hirr := hirr) (hcusp := hcusp) (n := n) (hn := hn)
    A hind q hq hquad E hleft hright f
  obtain ⟨c0, hfactor⟩ := raw_factorization (C := C) (F := F) (J := J) (rho := rho)
    (longest := longest) (hJ := hJ) (hminus := hminus) (hBN := hBN) (hroot := hroot)
    (hgeo := hgeo) (hinput := hinput) (hirr := hirr) (hcusp := hcusp)
    (n := n) (hn := hn) (Xi := Xi) (hext := hext) A hind E hright
  have hstep : c0 • A (E (D0 (A f))) = c0 • A (A (E (D0 f))) :=
    congrArg (fun x : V => c0 • A x) hU
  have hlin : A (c0 • A (E (D0 f))) = c0 • A (A (E (D0 f))) :=
    A.toLinearMap.map_smul c0 (A (E (D0 f)))
  have hlast : A (c0 • A (E (D0 f))) = A (K0 f) :=
    congrArg (fun x : V => A x) (hfactor f).symm
  exact (hfactor (A f)).trans (hstep.trans (hlin.symm.trans hlast))

end Feit.CarterOppositeGeneratorCommutationR28
