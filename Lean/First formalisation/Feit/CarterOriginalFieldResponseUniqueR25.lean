import Feit.CarterOriginalFieldResponseR25
import Feit.SemilinearCharacterTransportR22
import Feit.QuotientCharacterCommonReturnR11

/-! Two prescribed responses of the same original Levi extension have the
same quotient character. The proof compares full character identities using
the existing extension-line uniqueness theorem, including at zero character
values. The literal eta-inverse transports therefore agree as well. -/
noncomputable section
namespace Feit.CarterOriginalFieldResponseUniqueR25

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

private theorem line_unique_of_returns
    {H V : Type*} [Group H] [Finite H] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (N : Subgroup H) [N.Normal]
    (R : Representation ℂ H V)
    [Representation.IsIrreducible (R.comp N.subtype)]
    (gamma : ℂ ≃+* ℂ) (nu1 nu2 : H ⧸ N →* ℂˣ)
    (A1 A2 : V ≃ₛₗ[RingHomClass.toRingHom gamma] V)
    (h1 : ∀ h x, A1 (R h x) = (nu1 (QuotientGroup.mk' N h) : ℂ) • R h (A1 x))
    (h2 : ∀ h x, A2 (R h x) = (nu2 (QuotientGroup.mk' N h) : ℂ) • R h (A2 x)) :
    nu1 = nu2 := by
  letI : Nontrivial (Representation.asModule (R.comp N.subtype)) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ N) (Representation.asModule (R.comp N.subtype))
  letI : Nontrivial V := (Representation.asModuleEquiv (R.comp N.subtype)).symm.toEquiv.nontrivial
  have htrace (nu : H ⧸ N →* ℂˣ)
      (A : V ≃ₛₗ[RingHomClass.toRingHom gamma] V)
      (hA : ∀ h x, A (R h x) = (nu (QuotientGroup.mk' N h) : ℂ) • R h (A x))
      (h : H) : gamma (R.character h) =
        (nu (QuotientGroup.mk' N h) : ℂ) * R.character h := by
    have ht := SemilinearCharacterTransportR22.trace_transport gamma A
      (R h) ((nu (QuotientGroup.mk' N h) : ℂ) • R h) (hA h)
    simpa only [Representation.character, map_smul, smul_eq_mul] using ht.symm
  let T := WreathTensor.scalarTwist (nu1.comp (QuotientGroup.mk' N)) R
  have hT (h : H) : T.character h =
      (nu1 (QuotientGroup.mk' N h) : ℂ) * R.character h := by
    change LinearMap.trace ℂ V ((nu1 (QuotientGroup.mk' N h) : ℂ) • R h) = _
    rw [map_smul, smul_eq_mul, Representation.character]
  have hchar : Representation.character (R.comp N.subtype) = Representation.character (T.comp N.subtype) := by
    funext n
    change R.character (n : H) = T.character (n : H)
    have hn : QuotientGroup.mk' N (n : H) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr n.property
    rw [hT, hn, map_one, Units.val_one, one_mul]
  have hnu1 := CyclicExtensionDifference.line_unique N R T hchar nu1 hT
  have hnu2 := CyclicExtensionDifference.line_unique N R T hchar nu2
    (fun h => (hT h).trans ((htrace nu1 A1 h1 h).symm.trans (htrace nu2 A2 h2 h)))
  exact hnu1.trans hnu2.symm

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftSourceTransportR14 (lowerHom)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)
  (gamma : ℂ ≃+* ℂ)

include hirr hext in
/-- Equality holds for any two prescribed responses of the same Xi, and for
their already specified eta-inverse transports to the ambient quotient. -/
theorem quotient_lines_unique :
    letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
    ∀ (nu1 nu2 : carrier F.phi (C.levi J) 1 ⧸
        (lower F.phi (C.levi J)).subgroupOf (carrier F.phi (C.levi J) 1) →* ℂˣ)
      (A1 A2 : (Fin d → ℂ) ≃ₛₗ[RingHomClass.toRingHom gamma] (Fin d → ℂ)),
      (∀ h x, A1 (Xi h x) = (nu1 (QuotientGroup.mk'
        ((lower F.phi (C.levi J)).subgroupOf (carrier F.phi (C.levi J) 1)) h) : ℂ) •
          Xi h (A1 x)) →
      (∀ h x, A2 (Xi h x) = (nu2 (QuotientGroup.mk'
        ((lower F.phi (C.levi J)).subgroupOf (carrier F.phi (C.levi J) 1)) h) : ℂ) •
          Xi h (A2 x)) →
      nu1 = nu2 ∧
        transportedLine F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
          (orderOf F.phi) rfl (map_one F.phi)
          (by simpa only [one_pow] using (C.levi J).one_mem) nu1 =
        transportedLine F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
          (orderOf F.phi) rfl (map_one F.phi)
          (by simpa only [one_pow] using (C.levi J).one_mem) nu2 := by
  letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
  intro nu1 nu2 A1 A2 h1 h2
  letI : Representation.IsIrreducible rho := hirr
  let N := (lower F.phi (C.levi J)).subgroupOf (carrier F.phi (C.levi J) 1)
  letI : Representation.IsIrreducible (Xi.comp N.subtype) := by
    rw [CyclicLiftRestrictionR15.restriction_eq F.phi (C.levi J) 1 Xi rho hext]
    exact (Feit.isIrreducible_comp_iff_of_surjective _ _
      (CyclicLiftRestrictionR15.lowerEquiv F.phi (C.levi J) 1).symm.surjective).mpr hirr
  have hnu := line_unique_of_returns N Xi gamma nu1 nu2 A1 A2 h1 h2
  refine ⟨hnu, ?_⟩
  exact congrArg
    (transportedLine F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
      (orderOf F.phi) rfl (map_one F.phi)
      (by simpa only [one_pow] using (C.levi J).one_mem)) hnu

end Feit.CarterOriginalFieldResponseUniqueR25
