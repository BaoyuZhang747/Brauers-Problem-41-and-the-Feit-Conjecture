import Feit.G2PrincipalIsotypicCorrectionR27

/-! The normal action on the existing literal e00 range, and covariance of
the same corrected P. Only two normal/Hecke generator commutations are supplied;
range invariance and P covariance are derived. Original rational flag, Gamma
and character identifications remain separate structural attachments. -/
noncomputable section
namespace Feit.G2PrincipalMultiplicityGroupActionR27
open Representation Feit.G2PrincipalBlockMultiplicityR27 Feit.G2PrincipalSplitR27
open Feit.G2PrincipalIsotypicCorrectionR27 Feit.G2PrincipalHeckeEvaluationR26
open Feit.G2PrincipalHeckeSwapR26

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
  (q : ℚ) (ρ : Hecke q →ₐ[ℚ] Module.End ℚ V)
  (τ : Representation ℚ G V)
  (hτ : ∀ (g : G) (i : Fin 2), Commute (τ g) (ρ (gen q i)))

include hτ in
theorem normal_generator_commutation_to_hecke (g : G) (x : Hecke q) :
    Commute (τ g) (ρ x) := by
  change τ g * ρ x = ρ x * τ g
  refine CoxeterHeckePresentationR2.generator_induction ℚ CoxeterMatrix.G₂ (fun _ => q)
    (P := fun x => τ g * ρ x = ρ x * τ g) ?_ ?_ ?_ ?_ x
  · intro r
    rw [AlgHom.commutes]
    exact (Algebra.commutes r (τ g)).symm
  · intro i
    exact (hτ g i).eq
  · intro x y hx hy
    simp only [map_add, mul_add, add_mul, hx, hy]
  · intro x y hx hy
    simp only [map_mul]
    rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

def heckeIntertwinerAction : Hecke q →ₐ[ℚ] IntertwiningMap τ τ where
  toFun x :=
    { toLinearMap := ρ x
      isIntertwining' g := (normal_generator_commutation_to_hecke q ρ τ hτ g x).eq.symm }
  map_zero' := by apply IntertwiningMap.ext; exact map_zero ρ
  map_one' := by apply IntertwiningMap.ext; exact map_one ρ
  map_add' x y := by apply IntertwiningMap.ext; exact map_add ρ x y
  map_mul' x y := by apply IntertwiningMap.ext; exact map_mul ρ x y
  commutes' r := by apply IntertwiningMap.ext; exact ρ.commutes r

theorem heckeIntertwinerAction_value (x : Hecke q) :
    (heckeIntertwinerAction q ρ τ hτ x).toLinearMap = ρ x := rfl

variable (hq : 1 < q)

def multiplicityIntertwiner (b : Bool) : IntertwiningMap τ τ :=
  heckeIntertwinerAction q ρ τ hτ
    ((splitEquiv q hq).symm (block b (unitMatrix 0 0)))

theorem multiplicityIntertwiner_value (b : Bool) :
    (multiplicityIntertwiner q ρ τ hτ hq b).toLinearMap =
      component q hq ρ b (unitMatrix 0 0) := rfl

def multiplicityRepresentation (b : Bool) :
    Representation ℚ G (MultiplicitySpace q hq ρ b) :=
  (multiplicityIntertwiner q ρ τ hτ hq b).range.toRepresentation

theorem multiplicityRepresentation_apply (b : Bool) (g : G)
    (w : MultiplicitySpace q hq ρ b) :
    (multiplicityRepresentation q ρ τ hτ hq b g w).val = τ g w.val := rfl

include hτ in
theorem multiplicity_invariant (b : Bool) (g : G)
    (w : MultiplicitySpace q hq ρ b) :
    τ g w.val ∈ LinearMap.range (component q hq ρ b (unitMatrix 0 0)) :=
  (multiplicityRepresentation q ρ τ hτ hq b g w).property

def heckeLiftUnit (b : Bool) : (Hecke q)ˣ :=
  Units.map (splitEquiv q hq).symm.toAlgHom.toMonoidHom
    (liftUnit b (interchangeUnit q hq b))

theorem same_actingUnit (b : Bool) :
    HeckeBlockCorrectionR14.actingUnit τ (heckeIntertwinerAction q ρ τ hτ)
      (heckeLiftUnit q hq b) = actingUnit q hq ρ b := by
  apply Units.ext
  rfl

include hτ in
theorem actingUnit_normal_commutes (b : Bool) (g : G) :
    Commute (actingUnit q hq ρ b).val (τ g) := by
  change ρ ((splitEquiv q hq).symm (liftUnit b (interchangeUnit q hq b)).val) * τ g =
    τ g * ρ ((splitEquiv q hq).symm (liftUnit b (interchangeUnit q hq b)).val)
  exact (normal_generator_commutation_to_hecke q ρ τ hτ g _).eq.symm

variable (Γ : (Module.End ℚ V)ˣ)

theorem same_corrected (b : Bool) :
    HeckeBlockCorrectionR14.corrected τ (heckeIntertwinerAction q ρ τ hτ) Γ
      (heckeLiftUnit q hq b) = corrected q hq ρ Γ b := by
  change Γ * (HeckeBlockCorrectionR14.actingUnit τ
    (heckeIntertwinerAction q ρ τ hτ) (heckeLiftUnit q hq b))⁻¹ =
      Γ * (actingUnit q hq ρ b)⁻¹
  rw [same_actingUnit]

variable (φ : MulAut G)
  (hΓnormal : ∀ g : G, Γ.val * τ g * Γ.inv = τ (φ g))

include hτ hΓnormal in
theorem corrected_normal_covariance (b : Bool) (g : G) :
    (corrected q hq ρ Γ b).val * τ g * (corrected q hq ρ Γ b).inv = τ (φ g) := by
  have h := HeckeBlockCorrectionR14.corrected_covariance τ
    (heckeIntertwinerAction q ρ τ hτ) Γ (heckeLiftUnit q hq b)
    φ.toMonoidHom hΓnormal g
  rw [same_corrected] at h
  exact h

variable (hΓ : ∀ i : Fin 2, Γ.val * ρ (gen q i) = ρ (gen q i.rev) * Γ.val)

include hΓnormal in
theorem multiplicityCorrection_covariance (b : Bool) (g : G) :
    (multiplicityCorrection q hq ρ Γ hΓ b).val *
      multiplicityRepresentation q ρ τ hτ hq b g *
      (multiplicityCorrection q hq ρ Γ hΓ b).inv =
        multiplicityRepresentation q ρ τ hτ hq b (φ g) := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  change (corrected q hq ρ Γ b).val
    (τ g ((corrected q hq ρ Γ b).inv w.val)) = τ (φ g) w.val
  exact LinearMap.congr_fun
    (corrected_normal_covariance q ρ τ hτ hq Γ φ hΓnormal b g) w.val

end Feit.G2PrincipalMultiplicityGroupActionR27
