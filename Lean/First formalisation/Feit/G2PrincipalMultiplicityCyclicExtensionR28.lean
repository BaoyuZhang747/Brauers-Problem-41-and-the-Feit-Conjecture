import Feit.G2PrincipalMultiplicityGroupActionR27
import Feit.G2PrincipalNormalizedMultiplicityR27
import Feit.CyclicAutomorphismRepresentationR14

/-! The actual normalized multiplicity operator extends the same normal
representation on the original automorphism semidirect product. The quotient
return character is constructed from the derived scalar ratio. Original flag,
character and inertia identifications remain explicit background attachments. -/
noncomputable section
namespace Feit.G2PrincipalMultiplicityCyclicExtensionR28
open scoped TensorProduct
open Feit.G2PrincipalMultiplicityGroupActionR27 Feit.G2PrincipalNormalizedMultiplicityR27
open Feit.G2PrincipalBlockMultiplicityR27 Feit.G2PrincipalIsotypicCorrectionR27
open Feit.G2PrincipalHeckeEvaluationR26 Feit.G2PrincipalHeckeSwapR26
open Feit.CyclicAutomorphismAmbient

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
  (q : ℚ) (hq : 1 < q) (ρ : Hecke q →ₐ[ℚ] Module.End ℚ V)
  (τ : Representation ℚ G V)
  (hτ : ∀ (g : G) (i : Fin 2), Commute (τ g) (ρ (gen q i)))

def complexRepresentation (b : Bool) :
    Representation ℂ G (ComplexMultiplicitySpace q hq ρ b) :=
  (Module.End.baseChangeHom ℚ ℂ (MultiplicitySpace q hq ρ b)).toMonoidHom.comp
    (multiplicityRepresentation q ρ τ hτ hq b)

theorem complexRepresentation_tmul (b : Bool) (g : G) (z : ℂ)
    (w : MultiplicitySpace q hq ρ b) :
    complexRepresentation q hq ρ τ hτ b g (z ⊗ₜ[ℚ] w) =
      z ⊗ₜ[ℚ] (multiplicityRepresentation q ρ τ hτ hq b g w) := rfl

variable (Γ : (Module.End ℚ V)ˣ)
  (hΓ : ∀ i : Fin 2, Γ.val * ρ (gen q i) = ρ (gen q i.rev) * Γ.val)
  (φ : MulAut G)
  (hΓnormal : ∀ g : G, Γ.val * τ g * Γ.inv = τ (φ g))

include hΓnormal in
theorem normalized_covariance (b : Bool) (g : G) :
    (normalizedCorrection q hq ρ Γ hΓ b).val * complexRepresentation q hq ρ τ hτ b g *
      (normalizedCorrection q hq ρ Γ hΓ b).inv =
        complexRepresentation q hq ρ τ hτ b (φ g) := by
  have hp := congrArg (Module.End.baseChangeHom ℚ ℂ (MultiplicitySpace q hq ρ b))
    (multiplicityCorrection_covariance q ρ τ hτ hq Γ φ hΓnormal hΓ b g)
  simp only [map_mul] at hp
  change (chosenRoot q b • (multiplicityCorrection q hq ρ Γ hΓ b).val.baseChange ℂ) *
      (multiplicityRepresentation q ρ τ hτ hq b g).baseChange ℂ *
      ((chosenRoot q b)⁻¹ • (multiplicityCorrection q hq ρ Γ hΓ b).inv.baseChange ℂ) =
        (multiplicityRepresentation q ρ τ hτ hq b (φ g)).baseChange ℂ
  rw [smul_mul_assoc, smul_mul_smul_comm,
    mul_inv_cancel₀ (chosenRoot_ne_zero q hq b), one_smul]
  exact hp

variable (f : ℕ) (hperiod : Γ ^ (2 * f) = 1) (hphi : orderOf φ = 2 * f)

def extension (b : Bool) : Representation ℂ (Ambient φ) (ComplexMultiplicitySpace q hq ρ b) :=
  CyclicAutomorphismRepresentationR14.representation φ
    (complexRepresentation q hq ρ τ hτ b) (normalizedCorrection q hq ρ Γ hΓ b)
    (normalized_covariance q hq ρ τ hτ Γ hΓ φ hΓnormal b)
    (by rw [hphi]; exact normalizedCorrection_even_pow q hq ρ Γ hΓ b f hperiod)

theorem extension_inl (b : Bool) (g : G) :
    extension q hq ρ τ hτ Γ hΓ φ hΓnormal f hperiod hphi b (SemidirectProduct.inl g) =
      complexRepresentation q hq ρ τ hτ b g :=
  CyclicAutomorphismRepresentationR14.representation_inl _ _ _ _ _ g

theorem extension_generator (b : Bool) :
    extension q hq ρ τ hτ Γ hΓ φ hΓnormal f hperiod hphi b
      (CyclicAutomorphismRepresentationR14.generatorElement φ) =
        (normalizedCorrection q hq ρ Γ hΓ b).val :=
  CyclicAutomorphismRepresentationR14.representation_generator _ _ _ _ _

theorem extension_irreducible (b : Bool)
    (hirr : Representation.IsIrreducible (complexRepresentation q hq ρ τ hτ b)) :
    Representation.IsIrreducible
      (extension q hq ρ τ hτ Γ hΓ φ hΓnormal f hperiod hphi b) := by
  letI := hirr
  exact CyclicAutomorphismRepresentationR14.representation_irreducible _ _ _ _ _

def coefficientRatioUnit (b : Bool) (σ : ℂ ≃+* ℂ) : ℂˣ :=
  Units.mk0 (σ (chosenRoot q b) / chosenRoot q b)
    (div_ne_zero (by simpa using chosenRoot_ne_zero q hq b) (chosenRoot_ne_zero q hq b))

theorem coefficientRatioUnit_value (b : Bool) (σ : ℂ ≃+* ℂ) :
    (coefficientRatioUnit q hq b σ : ℂ) = σ (chosenRoot q b) / chosenRoot q b := rfl

theorem coefficientRatioUnit_even_pow (b : Bool) (σ : ℂ ≃+* ℂ) :
    coefficientRatioUnit q hq b σ ^ (2 * f) = 1 := by
  apply Units.ext
  exact coefficient_ratio_even_pow q hq b σ f

def returnLine (b : Bool) (σ : ℂ ≃+* ℂ) : Ambient φ ⧸ normal φ →* ℂˣ :=
  monoidHomOfForallMemZpowers (generator_spans φ) (by
    rw [generator_order, hphi]
    exact orderOf_dvd_of_pow_eq_one (coefficientRatioUnit_even_pow q hq f b σ))

theorem returnLine_generator (b : Bool) (σ : ℂ ≃+* ℂ) :
    returnLine q hq φ f hphi b σ (generator φ) = coefficientRatioUnit q hq b σ :=
  monoidHomOfForallMemZpowers_apply_gen _ _

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem coefficientMap_normal (b : Bool) (σ : ℂ ≃+* ℂ) (g : G)
    (x : ComplexMultiplicitySpace q hq ρ b) :
    coefficientMap q hq ρ b σ (complexRepresentation q hq ρ τ hτ b g x) =
      complexRepresentation q hq ρ τ hτ b g (coefficientMap q hq ρ b σ x) :=
  RationalSquareRootNormalizationR27.coefficientMap_commutes
    (MultiplicitySpace q hq ρ b) σ (multiplicityRepresentation q ρ τ hτ hq b g) x

theorem extension_coefficient_return (b : Bool) (σ : ℂ ≃+* ℂ)
    (a : Ambient φ) (x : ComplexMultiplicitySpace q hq ρ b) :
    coefficientMap q hq ρ b σ
      (extension q hq ρ τ hτ Γ hΓ φ hΓnormal f hperiod hphi b a x) =
      (returnLine q hq φ f hphi b σ (QuotientGroup.mk' (normal φ) a) : ℂ) •
        extension q hq ρ τ hτ Γ hΓ φ hΓnormal f hperiod hphi b a
          (coefficientMap q hq ρ b σ x) := by
  apply CyclicAutomorphismRepresentationR14.representation_semilinear_return
    φ (complexRepresentation q hq ρ τ hτ b) (normalizedCorrection q hq ρ Γ hΓ b)
    (normalized_covariance q hq ρ τ hτ Γ hΓ φ hΓnormal b)
    (by rw [hphi]; exact normalizedCorrection_even_pow q hq ρ Γ hΓ b f hperiod)
    σ (coefficientMap q hq ρ b σ) (returnLine q hq φ f hphi b σ)
    (coefficientMap_normal q hq ρ τ hτ b σ) _ a x
  intro y
  rw [returnLine_generator, coefficientRatioUnit_value]
  exact normalizedCorrection_coefficient_return q hq ρ Γ hΓ b σ y

end Feit.G2PrincipalMultiplicityCyclicExtensionR28
