import Feit.CyclicNormReturnExponent

/-! The original mixed lower line uses the exponent selected from the SAME
prescribed extension X. The existing cyclic norm theorem chooses this j;
the displayed original monomial formula then gives every Galois return.
Only the literal original carrier coordinates are required. No desired
return, chosen independent exponent, or new Galois theory is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedOriginalPhaseReturnsR49
open CyclicNormReturnExponent CyclicNormExtensionReturns

theorem fixed_unit_of_period
    (B p n : ℕ) (hn : n∣B*p) (t : cyclotomicClosureˣ) (ht : t^n=1)
    (hK : cyclotomicField (B*p)≤cyclotomicClosure)
    (sigma : (IntermediateField.restrict hK).fixingSubgroup) :
    Units.map sigma.val.toMonoidHom t=t := by
  have hv : ((t : cyclotomicClosure) : ℂ)∈cyclotomicField (B*p) :=
    cyclotomicField_le_of_dvd hn (mem_cyclotomicField_of_pow_eq_one
      (congrArg (fun z : cyclotomicClosureˣ => ((z : cyclotomicClosure) : ℂ)) ht))
  apply Units.ext
  exact (IntermediateField.mem_fixingSubgroup_iff _ sigma.val).mp sigma.property _
    ((IntermediateField.mem_restrict hK _).mpr hv)

theorem exists_original_phase_returns
    (a B p : ℕ) [NeZero B] [NeZero p]
    {z : cyclotomicClosure} (hz : IsPrimitiveRoot z (B*2^a))
    {A H : Type*} [Group A] [Finite A] [Group H]
    (N : Subgroup A) [N.Normal] (theta : Irr N) (X : CharacterExtensions N theta)
    (hA : BrauerRealisationInput A) (phi : A)
    (hgen : ∀ q : A⧸N, q∈Subgroup.zpowers (QuotientGroup.mk' N phi))
    (m : ℕ) (hcard : Nat.card (A⧸N)=2^a*m)
    (hfour : 4∣B) (hp : Odd p) (hBp : B.Coprime p)
    (htheta : theta.field≤cyclotomicField (B*p))
    (hX : X.val.field≤cyclotomicField (B*2^a*p))
    (hvalues : ∀ b : (N⊔Subgroup.zpowers (phi^(2^a)) : Subgroup A),
      X (b : A)∈cyclotomicField (B*p))
    (c u d h : H) (quotient : H→*A⧸N)
    (hqc : quotient c=1) (hqu : quotient u=1) (hqd : quotient d=1)
    (hqh : quotient h=QuotientGroup.mk' N phi)
    (hwords : ∀ x : H, ∃ r t v k : ℕ, x=(c^r*u^t*d^v)*h^k)
    (zeta xi eta : cyclotomicClosureˣ)
    (hzeta : zeta^B=1) (hxi : xi^p=1) (heta : eta^B=1) :
    ∃ j : Fin (2^a), ∀ Q : H→cyclotomicClosureˣ,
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
  obtain ⟨j,hreturn⟩ := exists_exponent a hz N theta X hA phi hgen m hcard
    hfour hp hBp htheta hX hvalues
  refine ⟨j,?_⟩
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
  have hfixz := fixed_unit_of_period B p B (dvd_mul_right B p) zeta hzeta hK sigma
  have hfixx := fixed_unit_of_period B p p (dvd_mul_left p B) xi hxi hK sigma
  have hfixe := fixed_unit_of_period B p B (dvd_mul_right B p) eta heta hK sigma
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

#check fixed_unit_of_period
#check exists_original_phase_returns
end Feit.E7MixedOriginalPhaseReturnsR49
