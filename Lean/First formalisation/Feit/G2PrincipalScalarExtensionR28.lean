import Feit.G2PrincipalMultiplicityGroupActionR27
import Feit.RationalSquareRootNormalizationR27
import Feit.CyclicAutomorphismRepresentationR14

/-! Rational extensions on the four literal scalar ranges. Gamma stabilizes
the equal-sign projectors; Gamma squared stabilizes every scalar projector.
The same restricted operators construct full and field cyclic extensions.
Original flag characters and their inertia identification remain separate. -/
noncomputable section
namespace Feit.G2PrincipalScalarExtensionR28
open scoped TensorProduct
open Feit.G2PrincipalSplitR27 Feit.G2PrincipalHeckeEvaluationR26
open Feit.G2PrincipalHeckeSwapR26 Feit.G2PrincipalScalarCharactersR26
open Feit.G2PrincipalIsotypicCorrectionR27 Feit.G2PrincipalMultiplicityGroupActionR27
open Feit.CyclicAutomorphismAmbient

def projector (q : ℚ) (hq : 1 < q) (a b : Bool) : Hecke q :=
  (splitEquiv q hq).symm ((fun p => if p = (a, b) then 1 else 0), 0, 0)

theorem projector_eq_scalarLift (q : ℚ) (hq : 1 < q) (a b : Bool) :
    projector q hq a b = scalarLift q a b := by
  apply (splitEquiv q hq).injective
  rw [projector, AlgEquiv.apply_symm_apply, splitEquiv_apply]
  apply Prod.ext
  · funext p
    change (if p = (a, b) then (1 : ℚ) else 0) = character q p.1 p.2 (scalarLift q a b)
    rw [character_scalarLift q hq]
    obtain ⟨c, d⟩ := p
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  · exact Prod.ext (plus_scalarLift q hq a b).symm (minus_scalarLift q hq a b).symm

theorem swap_projector (q : ℚ) (hq : 1 < q) (a b : Bool) :
    swap q (projector q hq a b) = projector q hq b a := by
  apply (splitEquiv q hq).injective
  rw [projector, split_swap_preimage, projector, AlgEquiv.apply_symm_apply]
  apply Prod.ext
  · funext p
    obtain ⟨c, d⟩ := p
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  · simp

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
  (q : ℚ) (hq : 1 < q) (ρ : Hecke q →ₐ[ℚ] Module.End ℚ V)
  (τ : Representation ℚ G V)
  (hτ : ∀ (g : G) (i : Fin 2), Commute (τ g) (ρ (gen q i)))

abbrev ScalarSpace (a b : Bool) := LinearMap.range (ρ (projector q hq a b))

def normalRepresentation (a b : Bool) : Representation ℚ G (ScalarSpace q hq ρ a b) :=
  (heckeIntertwinerAction q ρ τ hτ (projector q hq a b)).range.toRepresentation

theorem normalRepresentation_apply (a b : Bool) (g : G) (w : ScalarSpace q hq ρ a b) :
    (normalRepresentation q hq ρ τ hτ a b g w).val = τ g w.val := rfl

variable (Γ : (Module.End ℚ V)ˣ)
  (hΓ : ∀ i : Fin 2, Γ.val * ρ (gen q i) = ρ (gen q i.rev) * Γ.val)

include hΓ in
theorem gamma_projector (a b : Bool) :
    Γ.val * ρ (projector q hq a b) = ρ (projector q hq b a) * Γ.val := by
  rw [← swap_projector q hq a b]
  exact gamma_covariance q ρ Γ hΓ _

include hΓ in
theorem gamma_equal_commutes (a : Bool) : Commute Γ.val (ρ (projector q hq a a)) :=
  gamma_projector q hq ρ Γ hΓ a a

include hΓ in
theorem gamma_square_commutes (a b : Bool) :
    Commute (Γ ^ 2).val (ρ (projector q hq a b)) := by
  change Γ.val ^ 2 * ρ (projector q hq a b) = ρ (projector q hq a b) * Γ.val ^ 2
  rw [pow_two, mul_assoc, gamma_projector q hq ρ Γ hΓ a b,
    ← mul_assoc, gamma_projector q hq ρ Γ hΓ b a, mul_assoc]

section RangeExtension
variable (a b : Bool) (C : (Module.End ℚ V)ˣ) (ψ : MulAut G)
  (hC : Commute C.val (ρ (projector q hq a b)))
  (hnormal : ∀ g : G, C.val * τ g * C.inv = τ (ψ g))
  (hperiod : C ^ orderOf ψ = 1)

def rangeOperator : (Module.End ℚ (ScalarSpace q hq ρ a b))ˣ :=
  HeckeBlockRangeCorrectionR14.rangeUnit (ρ (projector q hq a b)) C hC

include hnormal in
theorem range_covariance (g : G) :
    (rangeOperator q hq ρ a b C hC).val * normalRepresentation q hq ρ τ hτ a b g *
      (rangeOperator q hq ρ a b C hC).inv = normalRepresentation q hq ρ τ hτ a b (ψ g) := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  change C.val (τ g (C.inv w.val)) = τ (ψ g) w.val
  exact LinearMap.congr_fun (hnormal g) w.val

def rationalExtension : Representation ℚ (Ambient ψ) (ScalarSpace q hq ρ a b) :=
  CyclicAutomorphismRepresentationR14.representation ψ (normalRepresentation q hq ρ τ hτ a b)
    (rangeOperator q hq ρ a b C hC) (range_covariance q hq ρ τ hτ a b C ψ hC hnormal)
    (HeckeBlockRangeCorrectionR14.rangeUnit_pow _ _ _ _ hperiod)

theorem rationalExtension_inl (g : G) :
    rationalExtension q hq ρ τ hτ a b C ψ hC hnormal hperiod (SemidirectProduct.inl g) =
      normalRepresentation q hq ρ τ hτ a b g :=
  CyclicAutomorphismRepresentationR14.representation_inl _ _ _ _ _ g

theorem rationalExtension_generator :
    rationalExtension q hq ρ τ hτ a b C ψ hC hnormal hperiod
      (CyclicAutomorphismRepresentationR14.generatorElement ψ) =
        (rangeOperator q hq ρ a b C hC).val :=
  CyclicAutomorphismRepresentationR14.representation_generator _ _ _ _ _

def complexExtension : Representation ℂ (Ambient ψ) (ℂ ⊗[ℚ] ScalarSpace q hq ρ a b) :=
  (Module.End.baseChangeHom ℚ ℂ (ScalarSpace q hq ρ a b)).toMonoidHom.comp
    (rationalExtension q hq ρ τ hτ a b C ψ hC hnormal hperiod)

theorem complexExtension_inl (g : G) :
    complexExtension q hq ρ τ hτ a b C ψ hC hnormal hperiod (SemidirectProduct.inl g) =
      (normalRepresentation q hq ρ τ hτ a b g).baseChange ℂ := by
  change (rationalExtension q hq ρ τ hτ a b C ψ hC hnormal hperiod
    (SemidirectProduct.inl g)).baseChange ℂ = _
  rw [rationalExtension_inl]

theorem complexExtension_generator :
    complexExtension q hq ρ τ hτ a b C ψ hC hnormal hperiod
      (CyclicAutomorphismRepresentationR14.generatorElement ψ) =
        (rangeOperator q hq ρ a b C hC).val.baseChange ℂ := by
  change (rationalExtension q hq ρ τ hτ a b C ψ hC hnormal hperiod
    (CyclicAutomorphismRepresentationR14.generatorElement ψ)).baseChange ℂ = _
  rw [rationalExtension_generator]

theorem complexExtension_irreducible
    (hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom ℚ ℂ (ScalarSpace q hq ρ a b)).toMonoidHom.comp
        (normalRepresentation q hq ρ τ hτ a b))) :
    Representation.IsIrreducible (complexExtension q hq ρ τ hτ a b C ψ hC hnormal hperiod) := by
  let R := (Module.End.baseChangeHom ℚ ℂ (ScalarSpace q hq ρ a b)).toMonoidHom.comp
    (normalRepresentation q hq ρ τ hτ a b)
  have heq : (complexExtension q hq ρ τ hτ a b C ψ hC hnormal hperiod).comp (normal ψ).subtype =
      R.comp (normalEquiv ψ).symm.toMonoidHom := by
    apply MonoidHom.ext
    intro n
    obtain ⟨g, rfl⟩ := (normalEquiv ψ).surjective n
    change complexExtension q hq ρ τ hτ a b C ψ hC hnormal hperiod (SemidirectProduct.inl g) =
      R ((normalEquiv ψ).symm ((normalEquiv ψ) g))
    rw [MulEquiv.symm_apply_apply]
    exact complexExtension_inl q hq ρ τ hτ a b C ψ hC hnormal hperiod g
  letI : Representation.IsIrreducible (R.comp (normalEquiv ψ).symm.toMonoidHom) :=
    (Feit.isIrreducible_comp_iff_of_surjective R (normalEquiv ψ).symm.toMonoidHom
      (normalEquiv ψ).symm.surjective).mpr hirr
  letI : Representation.IsIrreducible
      ((complexExtension q hq ρ τ hτ a b C ψ hC hnormal hperiod).comp (normal ψ).subtype) :=
    heq.symm ▸ inferInstance
  exact ModularCyclicExtension.irreducible_of_restriction (normal ψ) _

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem complexExtension_coefficient_fixed (σ : ℂ ≃+* ℂ) (x : Ambient ψ)
    (w : ℂ ⊗[ℚ] ScalarSpace q hq ρ a b) :
    RationalSquareRootNormalizationR27.coefficientMap (ScalarSpace q hq ρ a b) σ
      (complexExtension q hq ρ τ hτ a b C ψ hC hnormal hperiod x w) =
        complexExtension q hq ρ τ hτ a b C ψ hC hnormal hperiod x
          (RationalSquareRootNormalizationR27.coefficientMap (ScalarSpace q hq ρ a b) σ w) :=
  RationalSquareRootNormalizationR27.coefficientMap_commutes _ σ
    (rationalExtension q hq ρ τ hτ a b C ψ hC hnormal hperiod x) w
end RangeExtension

variable (φ : MulAut G)
  (hΓnormal : ∀ g : G, Γ.val * τ g * Γ.inv = τ (φ g))

include hΓnormal in
theorem gamma_square_normal (g : G) :
    (Γ ^ 2).val * τ g * (Γ ^ 2).inv = τ ((φ ^ 2) g) := by
  change (Γ.val * Γ.val) * τ g * (Γ.inv * Γ.inv) = τ (φ (φ g))
  calc
    (Γ.val * Γ.val) * τ g * (Γ.inv * Γ.inv) =
        Γ.val * (Γ.val * τ g * Γ.inv) * Γ.inv := by simp only [mul_assoc]
    _ = Γ.val * τ (φ g) * Γ.inv := by rw [hΓnormal]
    _ = τ (φ (φ g)) := hΓnormal (φ g)

variable (f : ℕ) (hperiod : Γ ^ (2 * f) = 1) (hphi : orderOf φ = 2 * f)

include hphi in
theorem field_order : orderOf (φ ^ 2) = f := by
  rw [orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0) (by rw [hphi]; exact dvd_mul_right 2 f), hphi]
  omega

include hperiod hphi in
theorem field_period : (Γ ^ 2) ^ orderOf (φ ^ 2) = 1 := by
  rw [field_order φ f hphi, ← pow_mul]
  exact hperiod

def equalSignExtension (a : Bool) : Representation ℚ (Ambient φ) (ScalarSpace q hq ρ a a) :=
  rationalExtension q hq ρ τ hτ a a Γ φ (gamma_equal_commutes q hq ρ Γ hΓ a)
    hΓnormal (by rw [hphi]; exact hperiod)

def fieldExtension (a b : Bool) : Representation ℚ (Ambient (φ ^ 2)) (ScalarSpace q hq ρ a b) :=
  rationalExtension q hq ρ τ hτ a b (Γ ^ 2) (φ ^ 2)
    (gamma_square_commutes q hq ρ Γ hΓ a b) (gamma_square_normal τ Γ φ hΓnormal)
    (field_period Γ φ f hperiod hphi)

theorem equalSignExtension_inl (a : Bool) (g : G) :
    equalSignExtension q hq ρ τ hτ Γ hΓ φ hΓnormal f hperiod hphi a
      (SemidirectProduct.inl g) = normalRepresentation q hq ρ τ hτ a a g :=
  rationalExtension_inl _ _ _ _ _ _ _ _ _ _ _ _ g

theorem fieldExtension_inl (a b : Bool) (g : G) :
    fieldExtension q hq ρ τ hτ Γ hΓ φ hΓnormal f hperiod hphi a b
      (SemidirectProduct.inl g) = normalRepresentation q hq ρ τ hτ a b g :=
  rationalExtension_inl _ _ _ _ _ _ _ _ _ _ _ _ g

end Feit.G2PrincipalScalarExtensionR28
