import Feit.E7MixedOriginalGivenPhaseR49
import Feit.E7MixedOriginalClosureRootsR49

/-! Select the phase from the prescribed upper character before any lower
carrier is chosen. Every subsequent carrier and monomial lower construction
uses this SAME exponent. The canonical roots agree with the native Kummer
root units; no return equality or lower carrier is supplied before selection. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedOriginalPhaseBeforeCarrierR49
open CyclicNormReturnExponent CyclicNormExtensionReturns CanonicalCyclicExtension
open E7MixedOriginalClosureRootsR49

theorem exists_original_phase_before_carrier
    (a B p : ℕ) [NeZero B] [NeZero p]
    {A : Type*} [Group A] [Finite A]
    (N : Subgroup A) [N.Normal] (theta : Irr N) (X : CharacterExtensions N theta)
    (hA : BrauerRealisationInput A) (phi : A)
    (hgen : ∀ q : A⧸N, q∈Subgroup.zpowers (QuotientGroup.mk' N phi))
    (m : ℕ) (hcard : Nat.card (A⧸N)=2^a*m)
    (hfour : 4∣B) (hp : Odd p) (hBp : B.Coprime p)
    (htheta : theta.field≤cyclotomicField (B*p))
    (hX : X.val.field≤cyclotomicField (B*2^a*p))
    (hvalues : ∀ b : (N⊔Subgroup.zpowers (phi^(2^a)) : Subgroup A),
      X (b : A)∈cyclotomicField (B*p)) :
    ∃ j : Fin (2^a),
      returnLine N theta X (cyclotomicField (B*p))
        ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a)) htheta hA =
        CyclotomicKummerCocycle.line hgen (cyclotomicField (B*p))
          ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
          (rootUnit a (primitiveRoot_isPrimitive (B*2^a))^j.val)
          (by rw [hcard]; exact root_power_mem_base a (primitiveRoot_isPrimitive (B*2^a)) m j.val) ∧
      ∀ {H : Type*} [Group H],
      ∀ (c u d h : H) (quotient : H→*A⧸N),
        quotient c=1 → quotient u=1 → quotient d=1 →
        quotient h=QuotientGroup.mk' N phi →
        (∀ x : H, ∃ r t v k : ℕ, x=(c^r*u^t*d^v)*h^k) →
      ∀ (zeta xi eta : cyclotomicClosureˣ),
        zeta^B=1 → xi^p=1 → eta^B=1 →
      ∀ Q : H→cyclotomicClosureˣ,
        (∀ r t v k : ℕ, Q ((c^r*u^t*d^v)*h^k)=
          zeta^r*xi^t*eta^v*(root (B*2^a)^j.val)^k) →
      ∀ sigma : (IntermediateField.restrict
          ((CyclicNormGeneratorLift.base_le a (B:=B) (p:=p)).trans
            (CyclicNormGeneratorLift.ambient_le a))).fixingSubgroup,
      ∀ x : H, Units.map sigma.val.toMonoidHom (Q x)=
        Q x * LinearCharacterGalois.closure
          (returnLine N theta X (cyclotomicField (B*p))
            ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
            htheta hA sigma) (quotient x) := by
  have hz : IsPrimitiveRoot (primitiveRoot (B*2^a)) (B*2^a) :=
    primitiveRoot_isPrimitive (B*2^a)
  obtain ⟨j,hreturn⟩ := CyclicNormReturnExponent.exists_exponent
    a hz N theta X hA phi hgen m hcard hfour hp hBp htheta hX hvalues
  refine ⟨j,hreturn,?_⟩
  intro H instH c u d h quotient hqc hqu hqd hqh hwords zeta xi eta hzeta hxi heta Q hQ
  have hroot : rootUnit a hz=root (B*2^a) := Units.ext rfl
  have hQroot : ∀ r t v k : ℕ, Q ((c^r*u^t*d^v)*h^k)=
      zeta^r*xi^t*eta^v*(rootUnit a hz^j.val)^k := by
    simpa only [hroot] using hQ
  exact E7MixedOriginalGivenPhaseR49.original_given_phase_returns
    a B p hz N theta X hA phi hgen m hcard htheta j hreturn
    c u d h quotient hqc hqu hqd hqh hwords zeta xi eta hzeta hxi heta Q hQroot

set_option pp.maxSteps 20000 in
#check exists_original_phase_before_carrier
end Feit.E7MixedOriginalPhaseBeforeCarrierR49
