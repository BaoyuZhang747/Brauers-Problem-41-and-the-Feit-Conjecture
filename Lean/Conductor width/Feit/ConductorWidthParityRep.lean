import Feit.ConductorWidthParityNorm

/-! The parity determinant ratio is a genuine linear character. Twisting
by its inverse gives a canonical normalized representation of the same
original group, with unchanged covariance. -/

noncomputable section
namespace Feit.ConductorWidthWeil
open CyclicIrreducibleExtension InvariantCharacterIntertwiners ProjectiveCochains

variable {A V : Type*} [Group A] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]
  (J : Module.End ℂ V) (hJ : J * J = 1)
  (R : Representation ℂ A V) (hc : ∀ g, Commute J (R g))

def parityRatioHom : A →* ℂˣ where
  toFun g := parityRatio J hJ (R.asGroupHom g) (hc g)
  map_one' := by
    change parityRatio J hJ (R.asGroupHom 1) _ = 1
    simpa only [map_one] using parityRatio_one J hJ
  map_mul' g h := by
    simpa only [map_mul] using parityRatio_mul J hJ (R.asGroupHom g) (R.asGroupHom h)
      (hc g) (hc h)

def normalizedParityUnits : A →* (Module.End ℂ V)ˣ :=
  correctedUnits (fun _ _ => 1) R.asGroupHom
    (fun g h => by simp only [map_one, one_mul, map_mul]) (map_one _)
    (parityRatioHom J hJ R hc) (map_one _)
    (fun g h => by simp only [coboundary, map_mul, div_self'])

def normalizeParityRepresentation : Representation ℂ A V :=
  (Units.coeHom _).comp (normalizedParityUnits J hJ R hc)

theorem normalizeParityRepresentation_units (g : A) :
    (normalizeParityRepresentation J hJ R hc).asGroupHom g =
      normalizeParityUnit J hJ (R.asGroupHom g) (hc g) := by
  apply Units.ext
  rfl

theorem normalizeParityRepresentation_apply (g : A) :
    normalizeParityRepresentation J hJ R hc g =
      ((parityRatioHom J hJ R hc g : ℂ)⁻¹) • R g := by
  change ((scalarUnit ((parityRatioHom J hJ R hc g)⁻¹) * R.asGroupHom g :
    (Module.End ℂ V)ˣ) : Module.End ℂ V) = _
  simp only [Units.val_mul, scalarUnit_coe, Units.val_inv_eq_inv_val,
    smul_mul_assoc, one_mul, Representation.asGroupHom_apply]

theorem normalizeParityRepresentation_commute (g : A) :
    Commute J (normalizeParityRepresentation J hJ R hc g) := by
  change Commute J (((normalizeParityRepresentation J hJ R hc).asGroupHom g :
    (Module.End ℂ V)ˣ) : Module.End ℂ V)
  rw [normalizeParityRepresentation_units]
  exact normalizeParityUnit_commute J hJ (R.asGroupHom g) (hc g)

theorem normalizeParityRepresentation_normalized
    (htr : LinearMap.trace ℂ V J = 1) (g : A) :
    ParityNormalized J hJ ((normalizeParityRepresentation J hJ R hc).asGroupHom g)
      (normalizeParityRepresentation_commute J hJ R hc g) := by
  have transfer (u v : (Module.End ℂ V)ˣ)
      (hu : Commute J (u : Module.End ℂ V)) (hv : Commute J (v : Module.End ℂ V))
      (he : u = v) : ParityNormalized J hJ u hu ↔ ParityNormalized J hJ v hv := by
    subst v
    rfl
  exact (transfer _ _ _ _ (normalizeParityRepresentation_units J hJ R hc g)).mpr
    (normalizeParityUnit_normalized J hJ htr (R.asGroupHom g) (hc g))

theorem normalizeParityRepresentation_covariance {H : Type*} [Group H]
    (ρ : Representation ℂ H V) (a : A →* MulAut H)
    (hcov : ∀ g h, R g * ρ h = ρ (a g h) * R g) (g : A) (h : H) :
    normalizeParityRepresentation J hJ R hc g * ρ h =
      ρ (a g h) * normalizeParityRepresentation J hJ R hc g := by
  rw [normalizeParityRepresentation_apply, smul_mul_assoc, mul_smul_comm, hcov]

end Feit.ConductorWidthWeil
