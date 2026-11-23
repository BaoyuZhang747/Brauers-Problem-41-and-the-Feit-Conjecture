import Feit.G2PrincipalParityResponseR28

/-! The even-f correction is one fixed inverse-I quotient twist of the SAME
upper extension. Its coefficient response is then trivial for every sigma
fixing the SAME lower zeta3. No sigma-dependent extension is selected. -/
noncomputable section
namespace Feit.G2PrincipalEvenTwistR28
open Feit.CyclicAutomorphismAmbient Feit.G2PrincipalParityResponseR28
open Feit.G2PrincipalMultiplicityCyclicExtensionR28
open Feit.G2PrincipalNormalizedMultiplicityR27
open Feit.G2PrincipalHeckeEvaluationR26 Feit.G2PrincipalHeckeSwapR26
open Feit.G2FixedSixCharacterR26

def iUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

theorem iUnit_even_period (f : ℕ) (hf : Even f) : iUnit ^ (2 * f) = 1 := by
  apply Units.ext
  change Complex.I ^ (2 * f) = 1
  obtain ⟨k, hk⟩ := (even_iff_exists_two_mul).mp hf
  rw [hk, ← mul_assoc, show 2 * 2 = 4 by decide, pow_mul, Complex.I_pow_four, one_pow]

variable {G : Type*} [Group G] (φ : MulAut G) (f : ℕ)
  (hphi : orderOf φ = 2 * f) (hf : Even f)

def iLine : Ambient φ ⧸ normal φ →* ℂˣ :=
  monoidHomOfForallMemZpowers (generator_spans φ) (by
    rw [generator_order, hphi]
    exact orderOf_dvd_of_pow_eq_one (iUnit_even_period f hf))

theorem iLine_generator : iLine φ f hphi hf (generator φ) = iUnit :=
  monoidHomOfForallMemZpowers_apply_gen _ _

def iResponse (σ : ℂ ≃+* ℂ) : Ambient φ ⧸ normal φ →* ℂˣ :=
  (Units.map σ.toMonoidHom).comp (iLine φ f hphi hf) * (iLine φ f hphi hf)⁻¹

theorem iResponse_value (σ : ℂ ≃+* ℂ) (a : Ambient φ ⧸ normal φ) :
    (iResponse φ f hphi hf σ a : ℂ) =
      σ (iLine φ f hphi hf a : ℂ) / (iLine φ f hphi hf a : ℂ) := by
  simp only [iResponse, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.inv_apply,
    Units.val_mul, Units.coe_map, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  rfl

variable (hq : 1 < (3 : ℚ) ^ f)

theorem returnLine_false_eq_response (σ : ℂ ≃+* ℂ)
    (hσ : σ (zeta3 : ℂ) = (zeta3 : ℂ)) :
    returnLine ((3 : ℚ) ^ f) hq φ f hphi false σ = iResponse φ f hphi hf σ := by
  have hg : returnLine ((3 : ℚ) ^ f) hq φ f hphi false σ (generator φ) =
      iResponse φ f hphi hf σ (generator φ) := by
    apply Units.ext
    rw [returnLine_generator, coefficientRatioUnit_value, iResponse_value, iLine_generator]
    exact (even_f_responses f hq hf σ hσ).2
  apply MonoidHom.ext
  intro a
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (generator_spans φ a)
  rw [map_zpow, map_zpow, hg]

include hf in
theorem returnLine_true_eq_one (σ : ℂ ≃+* ℂ)
    (hσ : σ (zeta3 : ℂ) = (zeta3 : ℂ)) :
    returnLine ((3 : ℚ) ^ f) hq φ f hphi true σ = 1 := by
  have hg : returnLine ((3 : ℚ) ^ f) hq φ f hphi true σ (generator φ) = 1 := by
    apply Units.ext
    rw [returnLine_generator, coefficientRatioUnit_value]
    exact (even_f_responses f hq hf σ hσ).1
  apply MonoidHom.ext
  intro a
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (generator_spans φ a)
  simp only [map_zpow, hg, one_zpow, MonoidHom.one_apply]

def inverseILine : Ambient φ →* ℂˣ :=
  ((iLine φ f hphi hf)⁻¹).comp (QuotientGroup.mk' (normal φ))

theorem inverseILine_inl (g : G) : inverseILine φ f hphi hf (SemidirectProduct.inl g) = 1 := by
  have hq0 : QuotientGroup.mk' (normal φ) (SemidirectProduct.inl g) = 1 := by
    apply (quotientEquiv φ).injective
    rw [quotientEquiv_mk, map_one]
    rfl
  simp only [inverseILine, MonoidHom.comp_apply, hq0, map_one]

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  (ρ : Hecke ((3 : ℚ) ^ f) →ₐ[ℚ] Module.End ℚ V)
  (τ : Representation ℚ G V)
  (hτ : ∀ (g : G) (i : Fin 2), Commute (τ g) (ρ (gen ((3 : ℚ) ^ f) i)))
  (Γ : (Module.End ℚ V)ˣ)
  (hΓ : ∀ i : Fin 2, Γ.val * ρ (gen ((3 : ℚ) ^ f) i) =
    ρ (gen ((3 : ℚ) ^ f) i.rev) * Γ.val)
  (hΓnormal : ∀ g : G, Γ.val * τ g * Γ.inv = τ (φ g))
  (hperiod : Γ ^ (2 * f) = 1)

local notation "upper" => extension ((3 : ℚ) ^ f) hq ρ τ hτ Γ hΓ φ hΓnormal f hperiod hphi false

def evenExtension : Representation ℂ (Ambient φ) (ComplexMultiplicitySpace ((3 : ℚ) ^ f) hq ρ false) :=
  WreathTensor.scalarTwist (inverseILine φ f hphi hf) upper

theorem evenExtension_inl (g : G) :
    evenExtension φ f hphi hf hq ρ τ hτ Γ hΓ hΓnormal hperiod (SemidirectProduct.inl g) =
      complexRepresentation ((3 : ℚ) ^ f) hq ρ τ hτ false g := by
  change (inverseILine φ f hphi hf (SemidirectProduct.inl g) : ℂ) • upper (SemidirectProduct.inl g) = _
  rw [inverseILine_inl, Units.val_one, one_smul, extension_inl]

theorem evenExtension_generator :
    evenExtension φ f hphi hf hq ρ τ hτ Γ hΓ hΓnormal hperiod
      (CyclicAutomorphismRepresentationR14.generatorElement φ) =
      Complex.I⁻¹ • (normalizedCorrection ((3 : ℚ) ^ f) hq ρ Γ hΓ false).val := by
  change (((iLine φ f hphi hf) (generator φ))⁻¹ : ℂˣ).val •
    upper (CyclicAutomorphismRepresentationR14.generatorElement φ) = _
  rw [iLine_generator, extension_generator]
  rfl

theorem evenExtension_irreducible
    (hirr : Representation.IsIrreducible (complexRepresentation ((3 : ℚ) ^ f) hq ρ τ hτ false)) :
    Representation.IsIrreducible (evenExtension φ f hphi hf hq ρ τ hτ Γ hΓ hΓnormal hperiod) := by
  apply (scalarTwist_irreducible_iff _ _).mpr
  exact extension_irreducible ((3 : ℚ) ^ f) hq ρ τ hτ Γ hΓ φ hΓnormal f hperiod hphi false hirr

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem evenExtension_coefficient_fixed (σ : ℂ ≃+* ℂ)
    (hσ : σ (zeta3 : ℂ) = (zeta3 : ℂ)) (a : Ambient φ)
    (x : ComplexMultiplicitySpace ((3 : ℚ) ^ f) hq ρ false) :
    coefficientMap ((3 : ℚ) ^ f) hq ρ false σ
      (evenExtension φ f hphi hf hq ρ τ hτ Γ hΓ hΓnormal hperiod a x) =
    evenExtension φ f hphi hf hq ρ τ hτ Γ hΓ hΓnormal hperiod a
      (coefficientMap ((3 : ℚ) ^ f) hq ρ false σ x) := by
  change coefficientMap ((3 : ℚ) ^ f) hq ρ false σ
    ((inverseILine φ f hphi hf a : ℂ) • upper a x) =
    (inverseILine φ f hphi hf a : ℂ) • upper a (coefficientMap ((3 : ℚ) ^ f) hq ρ false σ x)
  rw [map_smulₛₗ, RingEquiv.coe_toRingHom, extension_coefficient_return,
    returnLine_false_eq_response φ f hphi hf hq σ hσ, iResponse_value, smul_smul]
  congr 1
  simp only [inverseILine, MonoidHom.comp_apply, MonoidHom.inv_apply,
    Units.val_inv_eq_inv_val]
  rw [map_inv₀, div_eq_mul_inv, ← mul_assoc,
    inv_mul_cancel₀ (by simpa using Units.ne_zero (iLine φ f hphi hf (QuotientGroup.mk' (normal φ) a))), one_mul]

end Feit.G2PrincipalEvenTwistR28
