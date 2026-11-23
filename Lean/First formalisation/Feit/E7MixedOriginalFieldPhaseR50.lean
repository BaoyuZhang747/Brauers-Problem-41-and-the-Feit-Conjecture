import Feit.E7MixedOriginalGenericPhaseR49

/-! Additive field-bound interface for the SAME given chi, rho and upper X.
The internal phase core accepts chi.field <= the construction field; the
original exact-sqrt(3) and native order-six twelfth bounds both imply that
containment. It selects one phase before every lower carrier by the existing
native theorem. No exact-sqrt(3) field equality is inferred here, and no
standalone manuscript/source credit is assigned to this internal interface. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedOriginalFieldPhaseR50
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicNormExtensionReturns E7MixedOriginalIndexR49 E7MixedOriginalClosureRootsR49

theorem twelfth_field_le_construction (p : ℕ) {D : Type*} [Group D]
    (chi : Irr D) (hchi : chi.field≤cyclotomicField 12) :
    chi.field≤cyclotomicField (index p*p) := by
  have hdiv : 12∣index p*p :=
    (by decide : 12∣24).trans ((twenty_four_dvd p).trans (dvd_mul_right (index p) p))
  exact hchi.trans (cyclotomicField_le_of_dvd hdiv)

theorem sqrt_three_field_le_construction (p : ℕ) {D : Type*} [Group D]
    (chi : Irr D)
    (hchi : chi.field=IntermediateField.adjoin ℚ {(Real.sqrt 3 : ℂ)}) :
    chi.field≤cyclotomicField (index p*p) := by
  apply twelfth_field_le_construction p chi
  rw [hchi,←SmallUnitaryTwelfthFieldJoinR27.real_sqrt_three_join]
  exact le_sup_right

theorem original_irr_field_inputs_of_le
    (p a : ℕ) {D S A M : Type*} [Group D] [Group S] [Group A]
    (chi : Irr D) (rho : Irr S) (X : Irr A)
    (restriction : S→D) (middle : M→A)
    (hchi : chi.field≤cyclotomicField (index p*p))
    (hrestriction : ∀ s, chi (restriction s)=rho s)
    (hX : X.field≤cyclotomicField (24*2^a*p))
    (hmiddle : ∀ m, X (middle m)∈(⊥ : IntermediateField ℚ ℂ)) :
    chi.field≤cyclotomicField (index p*p) ∧
    rho.field≤cyclotomicField (index p*p) ∧
    X.field≤cyclotomicField (index p*2^a*p) ∧
    ∀ m, X (middle m)∈cyclotomicField (index p*p) := by
  refine ⟨hchi,?_,?_,?_⟩
  · apply characterField_le_iff.mpr
    intro s
    rw [←hrestriction s]
    exact hchi (mem_characterField chi (restriction s))
  · exact hX.trans (cyclotomicField_le_of_dvd
      (Nat.mul_dvd_mul_right
        (Nat.mul_dvd_mul_right (twenty_four_dvd p) (2^a)) p))
  · intro m
    exact (show (⊥ : IntermediateField ℚ ℂ)≤cyclotomicField (index p*p)
      from bot_le) (hmiddle m)

theorem exists_original_phase_of_field_bound
    (p a f m : ℕ) (hp : p.Prime) (hres : p%12=5 ∨ p%12=7)
    {D S : Type*} [Group D] [Group S] [Finite S]
    (chi : Irr D) (rho : Irr S) (phiS : MulAut S)
    (X : CharacterExtensions (normal phiS) (normalCharacter phiS rho))
    (hA : BrauerRealisationInput (Ambient phiS))
    (restriction : S→D)
    (hchi : chi.field≤cyclotomicField (index p*p))
    (hrestriction : ∀ s, chi (restriction s)=rho s)
    (hX : X.val.field≤cyclotomicField (24*2^a*p))
    (hmiddle : ∀ b : (normal phiS⊔Subgroup.zpowers
      ((generatorElement phiS)^(2^a)) : Subgroup (Ambient phiS)),
      X (b : Ambient phiS)∈(⊥ : IntermediateField ℚ ℂ))
    (horder : orderOf phiS=f) (hf : f=2^a*m) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : NeZero (index p) := ⟨Nat.ne_of_gt (index_positive p hp.one_lt)⟩
    chi.field≤cyclotomicField (index p*p) ∧
    rho.field≤cyclotomicField (index p*p) ∧
    X.val.field≤cyclotomicField (index p*2^a*p) ∧
    ∃ htheta : (normalCharacter phiS rho).field≤cyclotomicField (index p*p),
    ∃ j : Fin (2^a),
      ∀ {H : Type*} [Group H],
      ∀ (c u d h : H) (quotient : H→*(Ambient phiS)⧸normal phiS),
        quotient c=1 → quotient u=1 → quotient d=1 →
        quotient h=QuotientGroup.mk' (normal phiS) (generatorElement phiS) →
        (∀ x : H, ∃ r t v k : ℕ, x=(c^r*u^t*d^v)*h^k) →
      ∀ (zeta xi eta : cyclotomicClosureˣ),
        zeta^(index p)=1 → xi^p=1 → eta^(index p)=1 →
      ∀ Q : H→cyclotomicClosureˣ,
        (∀ r t v k : ℕ, Q ((c^r*u^t*d^v)*h^k)=
          zeta^r*xi^t*eta^v*(root (index p*2^a)^j.val)^k) →
      ∀ sigma : (IntermediateField.restrict
          ((CyclicNormGeneratorLift.base_le a (B:=index p) (p:=p)).trans
            (CyclicNormGeneratorLift.ambient_le a))).fixingSubgroup,
      ∀ x : H, Units.map sigma.val.toMonoidHom (Q x)=
        Q x * LinearCharacterGalois.closure
          (returnLine (normal phiS) (normalCharacter phiS rho) X
            (cyclotomicField (index p*p))
            ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
            htheta hA sigma) (quotient x) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (index p) := ⟨Nat.ne_of_gt (index_positive p hp.one_lt)⟩
  obtain ⟨hchiK,hrhoK,hXK,hvalues⟩ :=
    original_irr_field_inputs_of_le p a chi rho X.val
      restriction
      (fun b : (normal phiS⊔Subgroup.zpowers ((generatorElement phiS)^(2^a)) :
        Subgroup (Ambient phiS)) => (b : Ambient phiS))
      hchi hrestriction hX hmiddle
  have htheta : (normalCharacter phiS rho).field≤cyclotomicField (index p*p) := by
    rw [normalCharacter_field]
    exact hrhoK
  have hcard : Nat.card ((Ambient phiS)⧸normal phiS)=2^a*m :=
    (quotient_card phiS).trans (horder.trans hf)
  obtain ⟨j,_,hcarrier⟩ :=
    E7MixedOriginalPhaseBeforeCarrierR49.exists_original_phase_before_carrier
      a (index p) p (normal phiS) (normalCharacter phiS rho) X hA
      (generatorElement phiS) (generator_spans phiS) m hcard
      (four_dvd p) (odd_of_residue p hres) (index_coprime p hp hres)
      htheta hXK hvalues
  exact ⟨hchiK,hrhoK,hXK,htheta,j,hcarrier⟩

set_option pp.maxSteps 20000 in
#check twelfth_field_le_construction
set_option pp.maxSteps 20000 in
#check sqrt_three_field_le_construction
set_option pp.maxSteps 20000 in
#check original_irr_field_inputs_of_le
set_option pp.maxSteps 20000 in
#check exists_original_phase_of_field_bound
end Feit.E7MixedOriginalFieldPhaseR50
