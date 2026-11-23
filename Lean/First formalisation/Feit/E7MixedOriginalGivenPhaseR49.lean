import Feit.E7MixedOriginalPhaseReturnsR49

/-! Quantifier-order connection for the original mixed construction.
The SAME j is chosen by CyclicNormReturnExponent.exists_exponent before
the Lang element, delta, carrier H, or Q is constructed. This theorem
specializes its exact return-line equality to any resulting H(j) and Q(j).
It makes no new exponent choice and supplies no independent return line. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedOriginalGivenPhaseR49
open CyclicNormReturnExponent CyclicNormExtensionReturns

theorem original_given_phase_returns
    (a B p : ℕ) [NeZero B] [NeZero p]
    {z : cyclotomicClosure} (hz : IsPrimitiveRoot z (B*2^a))
    {A : Type*} [Group A] [Finite A]
    (N : Subgroup A) [N.Normal] (theta : Irr N) (X : CharacterExtensions N theta)
    (hA : BrauerRealisationInput A) (phi : A)
    (hgen : ∀ q : A⧸N, q∈Subgroup.zpowers (QuotientGroup.mk' N phi))
    (m : ℕ) (hcard : Nat.card (A⧸N)=2^a*m)
    (htheta : theta.field≤cyclotomicField (B*p))
    (j : Fin (2^a))
    (hreturn : returnLine N theta X (cyclotomicField (B*p))
      ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a)) htheta hA =
      CyclotomicKummerCocycle.line hgen (cyclotomicField (B*p))
        ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
        (rootUnit a hz^j.val)
        (by rw [hcard]; exact root_power_mem_base a hz m j.val))
    {H : Type*} [Group H]
    (c u d h : H) (quotient : H→*A⧸N)
    (hqc : quotient c=1) (hqu : quotient u=1) (hqd : quotient d=1)
    (hqh : quotient h=QuotientGroup.mk' N phi)
    (hwords : ∀ x : H, ∃ r t v k : ℕ, x=(c^r*u^t*d^v)*h^k)
    (zeta xi eta : cyclotomicClosureˣ)
    (hzeta : zeta^B=1) (hxi : xi^p=1) (heta : eta^B=1) :
    ∀ Q : H→cyclotomicClosureˣ,
      (∀ r t v k : ℕ, Q ((c^r*u^t*d^v)*h^k)=
        zeta^r*xi^t*eta^v*(rootUnit a hz^j.val)^k) →
      ∀ sigma : (IntermediateField.restrict
          ((CyclicNormGeneratorLift.base_le a (B:=B) (p:=p)).trans
            (CyclicNormGeneratorLift.ambient_le a))).fixingSubgroup,
      ∀ x : H, Units.map sigma.val.toMonoidHom (Q x)=
        Q x * LinearCharacterGalois.closure
          (returnLine N theta X (cyclotomicField (B*p))
            ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
            htheta hA sigma) (quotient x) := by
  intro Q hQ sigma x
  let hK := (CyclicNormGeneratorLift.base_le a (B:=B) (p:=p)).trans
    (CyclicNormGeneratorLift.ambient_le a)
  let ell := LinearCharacterGalois.closure
    (returnLine N theta X (cyclotomicField (B*p)) hK htheta hA sigma)
  let omega := rootUnit a hz^j.val
  have hphase : Units.map sigma.val.toMonoidHom omega=
      omega*ell (QuotientGroup.mk' N phi) := by
    have he : ell (QuotientGroup.mk' N phi)=CyclotomicKummerCocycle.ratio omega sigma.val := by
      dsimp only [ell]
      rw [hreturn]
      exact CyclotomicKummerCocycle.closure_line_generator _ _ _ _ _ sigma
    rw [he]
    change Units.map sigma.val.toMonoidHom omega=
      omega*(Units.map sigma.val.toMonoidHom omega/omega)
    exact (mul_div_cancel _ _).symm
  have hfixz := E7MixedOriginalPhaseReturnsR49.fixed_unit_of_period B p B (dvd_mul_right B p) zeta hzeta hK sigma
  have hfixx := E7MixedOriginalPhaseReturnsR49.fixed_unit_of_period B p p (dvd_mul_left p B) xi hxi hK sigma
  have hfixe := E7MixedOriginalPhaseReturnsR49.fixed_unit_of_period B p B (dvd_mul_right B p) eta heta hK sigma
  obtain ⟨r,t,v,k,rfl⟩ := hwords x
  change Units.map sigma.val.toMonoidHom (Q ((c^r*u^t*d^v)*h^k))=
    Q ((c^r*u^t*d^v)*h^k)*ell (quotient ((c^r*u^t*d^v)*h^k))
  rw [hQ]
  have hq : ell (quotient ((c^r*u^t*d^v)*h^k))=
      ell (QuotientGroup.mk' N phi)^k := by
    simp only [map_mul,map_pow,hqc,hqu,hqd,hqh,map_one,one_pow,one_mul]
  rw [hq]
  change Units.map sigma.val.toMonoidHom (zeta^r*xi^t*eta^v*omega^k)=
    (zeta^r*xi^t*eta^v*omega^k)*ell (QuotientGroup.mk' N phi)^k
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,hfixz,hfixx,hfixe,hphase,mul_pow]
  simp only [mul_assoc]

#check original_given_phase_returns
end Feit.E7MixedOriginalGivenPhaseR49
