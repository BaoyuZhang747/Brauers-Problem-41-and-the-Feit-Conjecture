import Feit.CarterCoefficientNormalizationR15

/-! Invertible coefficient covariance implies the actual Levi character
invariance. Two such coefficients differ by a nonzero scalar, using only
irreducibility of the original lower representation. -/
noncomputable section
namespace Feit.CarterCoefficientSchurR15
open CarterCoefficientIntertwinerR15 CyclicIrreducibleExtension

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V]
  (L : Subgroup G) (ρ : Representation ℂ L V)
  (t : G) (ht : t ∈ Subgroup.normalizer (L : Set G))
  (T : (Module.End ℂ V)ˣ)
  (hT : ∀ (l : L) (v : V), T.val (ρ (inverseLeviAction L t ht l) v) = ρ l (T.val v))

include hT in
theorem character_fixed (l : L) :
    ρ.character (inverseLeviAction L t ht l) = ρ.character l := by
  have hu : T * ρ.asGroupHom (inverseLeviAction L t ht l) = ρ.asGroupHom l * T := by
    apply Units.ext
    apply LinearMap.ext
    intro v
    exact hT l v
  have hc : ρ.asGroupHom l = T * ρ.asGroupHom (inverseLeviAction L t ht l) * T⁻¹ := by
    rw [hu, mul_assoc, mul_inv_cancel, mul_one]
  have hv := congrArg Units.val hc
  change ρ l = T.val * ρ (inverseLeviAction L t ht l) * (T⁻¹).val at hv
  change LinearMap.trace ℂ V (ρ (inverseLeviAction L t ht l)) = LinearMap.trace ℂ V (ρ l)
  rw [hv, LinearMap.trace_conj]

variable [Representation.IsIrreducible ρ]

include hT in
theorem exists_scalar (S : (Module.End ℂ V)ˣ)
    (hS : ∀ (l : L) (v : V), S.val (ρ (inverseLeviAction L t ht l) v) = ρ l (S.val v)) :
    ∃ c : ℂˣ, T = scalarUnit c * S := by
  letI : FiniteDimensional ℂ V :=
    ScalarEndomorphismAbsoluteIrreducibilityR2.finiteDimensional_of_irreducible ρ
  letI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ L) ρ.asModule
  letI : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  have hTu (l : L) : T * ρ.asGroupHom (inverseLeviAction L t ht l) = ρ.asGroupHom l * T := by
    apply Units.ext
    apply LinearMap.ext
    intro v
    exact hT l v
  have hSu (l : L) : S * ρ.asGroupHom (inverseLeviAction L t ht l) = ρ.asGroupHom l * S := by
    apply Units.ext
    apply LinearMap.ext
    intro v
    exact hS l v
  have hcomm (l : L) : Commute (T * S⁻¹) (ρ.asGroupHom l) := by
    change T * S⁻¹ * ρ.asGroupHom l = ρ.asGroupHom l * (T * S⁻¹)
    calc
      _ = T * (S⁻¹ * (ρ.asGroupHom l * S)) * S⁻¹ := by group
      _ = T * (S⁻¹ * (S * ρ.asGroupHom (inverseLeviAction L t ht l))) * S⁻¹ := by rw [← hSu]
      _ = (T * ρ.asGroupHom (inverseLeviAction L t ht l)) * S⁻¹ := by group
      _ = (ρ.asGroupHom l * T) * S⁻¹ := by rw [hTu]
      _ = _ := mul_assoc _ _ _
  obtain ⟨c, hc⟩ := scalar_unit_of_commutes ρ (T * S⁻¹) hcomm
  refine ⟨c, ?_⟩
  have he := congrArg (fun z : (Module.End ℂ V)ˣ => z * S) hc
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using he

end Feit.CarterCoefficientSchurR15
