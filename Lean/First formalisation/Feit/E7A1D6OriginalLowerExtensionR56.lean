import Feit.E7A1D6ConstructedNonlinearSourceR55
import Feit.CyclicLiftInvariantExtensionR31
import Mathlib.Data.Nat.Prime.Basic

/-! Construct the extension of the SAME nonlinear source lambda=kappa*psi
on its original lower cyclic carrier. The positive field power law for the
quadratic line and the unique adjoint D4 source's field invariance imply
invariance of this literal lambda. The retained cyclic extension theorem
then constructs Xi on the same Fin d space. Actual quotient covariance and
published source applicability remain explicit inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalLowerExtensionR56
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I)
  {H : Type*} [Group H] {d p : ℕ}
  (psiQ : Representation ℚ H (Fin d → ℚ)) (pi : C.levi J →* H)
  (kappa : C.levi J →* ℂˣ) (fH : MulAut H)
  (hp2 : p.Coprime 2) (hsquare : ∀ l, kappa l ^ 2 = 1)
  (hFp : ∀ l, kappa (lowerAction F.phi (C.levi J) 1 (F.levi_map J)
    (Subgroup.one_mem _) l) = kappa l ^ p)
  (hcov : ∀ l, pi (lowerAction F.phi (C.levi J) 1 (F.levi_map J)
    (Subgroup.one_mem _) l) = fH (pi l))
  (hpsi : ∀ z, (coordinateScalarExtension (algebraMap ℚ ℂ) psiQ).character (fH z) =
    (coordinateScalarExtension (algebraMap ℚ ℂ) psiQ).character z)

include hp2 hsquare hFp hcov hpsi in
/-- Field invariance follows on the same inflated and twisted source model. -/
theorem original_nonlinear_invariant :
    ∀ l : C.levi J,
      (E7A1D6ConstructedNonlinearSourceR55.original_representation psiQ pi kappa).character
        (lowerAction F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _) l) =
      (E7A1D6ConstructedNonlinearSourceR55.original_representation psiQ pi kappa).character l := by
  intro l
  obtain ⟨r, hr⟩ := Nat.coprime_two_right.mp hp2
  have hk : kappa (lowerAction F.phi (C.levi J) 1 (F.levi_map J)
      (Subgroup.one_mem _) l) = kappa l := by
    rw [hFp, hr, pow_add, pow_mul, hsquare, one_pow, pow_one, one_mul]
  rw [E7A1D6ConstructedNonlinearSourceR55.original_trace,
    E7A1D6ConstructedNonlinearSourceR55.original_trace, hk, hcov, hpsi]

include hp2 hsquare hFp hcov hpsi in
/-- The retained cyclic theorem supplies Xi and its exact restriction. -/
theorem original_nonlinear_extension
    (hpi : Function.Surjective pi)
    (hirr : IsIrreducible (coordinateScalarExtension (algebraMap ℚ ℂ) psiQ)) :
    ∃ Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ),
      ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) =
        E7A1D6ConstructedNonlinearSourceR55.original_representation psiQ pi kappa l := by
  exact CyclicLiftInvariantExtensionR31.exists_representation
    F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
    (orderOf F.phi) rfl (map_one F.phi)
    (by simpa only [one_pow] using (C.levi J).one_mem)
    (E7A1D6ConstructedNonlinearSourceR55.original_representation psiQ pi kappa)
    (E7A1D6ConstructedNonlinearSourceR55.original_irreducible psiQ pi kappa hpi hirr)
    (original_nonlinear_invariant C F J psiQ pi kappa fH hp2 hsquare hFp hcov hpsi)

end Feit.E7A1D6OriginalLowerExtensionR56
