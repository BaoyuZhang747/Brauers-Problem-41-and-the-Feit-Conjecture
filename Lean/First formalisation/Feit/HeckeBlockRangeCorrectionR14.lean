import Feit.HeckeBlockCorrectionR14
import Feit.SemilinearRangeRestrictionR2

/-! Restrict the same corrected unit and coefficient comparison to the literal
range of the selected acting idempotent. Stability, power and covariance are
derived. The semilinear map need only fix this element and B, not all K-scalars.
Primitive-range irreducibility and finite dimension are supplied by the separate
actual corner theorems; neither is an assumption or conclusion of this module. -/

noncomputable section
namespace Feit.HeckeBlockRangeCorrectionR14

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

section Units
variable (E : Module.End K V) (C : (Module.End K V)ˣ)
  (hC : Commute (C : Module.End K V) E)

/-- Both inverse operators lie in the actual centralizer of E. -/
def centralizerUnit : (IdempotentRangeRestrictionR2.commutingOperators E)ˣ where
  val := ⟨C, by
    intro f hf
    have hf' : f = E := Set.mem_singleton_iff.mp hf
    subst f
    exact hC.eq.symm⟩
  inv := ⟨↑C⁻¹, by
    intro f hf
    have hf' : f = E := Set.mem_singleton_iff.mp hf
    subst f
    exact hC.units_inv_left.eq.symm⟩
  val_inv := by apply Subtype.ext; exact C.mul_inv
  inv_val := by apply Subtype.ext; exact C.inv_mul

def rangeUnit : (Module.End K (LinearMap.range E))ˣ :=
  Units.map (IdempotentRangeRestrictionR2.restrictionHom E).toMonoidHom
    (centralizerUnit E C hC)

theorem rangeUnit_apply (x : LinearMap.range E) :
    ((rangeUnit E C hC : Module.End K (LinearMap.range E)) x : V) =
      (C : Module.End K V) (x : V) := rfl

theorem rangeUnit_inv_apply (x : LinearMap.range E) :
    ((↑(rangeUnit E C hC)⁻¹ : Module.End K (LinearMap.range E)) x : V) =
      (↑C⁻¹ : Module.End K V) (x : V) := rfl

theorem rangeUnit_pow (r : ℕ) (hr : C ^ r = 1) : rangeUnit E C hC ^ r = 1 := by
  have hc : centralizerUnit E C hC ^ r = 1 := by
    apply Units.ext
    apply Subtype.ext
    change (C : Module.End K V) ^ r = 1
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hr
  change (Units.map (IdempotentRangeRestrictionR2.restrictionHom E).toMonoidHom
    (centralizerUnit E C hC)) ^ r = 1
  rw [← map_pow, hc, map_one]
end Units

section Correction
open HeckeBlockCorrectionR14

variable {G A : Type*} [Group G] [Semiring A] [Algebra K A]
  (ρ : Representation K G V) (α : A →ₐ[K] Representation.IntertwiningMap ρ ρ)
  (D : (Module.End K V)ˣ) (B : Aˣ)
  (hinner : ∀ a : A,
    (D : Module.End K V) * actionMap ρ α a * ↑D⁻¹ =
      (actingUnit ρ α B : Module.End K V) * actionMap ρ α a *
        ↑(actingUnit ρ α B)⁻¹)
  (e : A)

/-- The restricted unit acts on exactly the existing range representation. -/
def correctedRange : (Module.End K (LinearMap.range (α e).toLinearMap))ˣ :=
  rangeUnit (α e).toLinearMap (corrected ρ α D B)
    (corrected_commutes ρ α D B hinner e)

theorem correctedRange_apply (x : LinearMap.range (α e).toLinearMap) :
    (((correctedRange ρ α D B hinner e).val : Module.End K (LinearMap.range (α e).toLinearMap)) x : V) =
      (corrected ρ α D B : Module.End K V) (x : V) := rfl

theorem correctedRange_pow (r : ℕ) (hD : D ^ r = 1) (hB : B ^ r = 1) :
    correctedRange ρ α D B hinner e ^ r = 1 :=
  rangeUnit_pow _ _ _ r (corrected_pow ρ α D B hinner r hD hB)

theorem correctedRange_covariance (φ : G →* G)
    (hD : ∀ g, (D : Module.End K V) * ρ g * ↑D⁻¹ = ρ (φ g)) (g : G) :
    let R : Representation K G (LinearMap.range (α e).toLinearMap) :=
      (α e).range.toRepresentation
    (correctedRange ρ α D B hinner e).val * R g *
        ((correctedRange ρ α D B hinner e)⁻¹).val = R (φ g) := by
  dsimp only
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (corrected ρ α D B : Module.End K V)
    (ρ g ((↑(corrected ρ α D B)⁻¹ : Module.End K V) (x : V))) = ρ (φ g) (x : V)
  exact LinearMap.congr_fun (corrected_covariance ρ α D B φ hD g) (x : V)

variable (σ : K ≃+* K)

local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

variable (S : V ≃ₛₗ[σ.toRingHom] V)
  (hE : ∀ x, S ((α e).toLinearMap x) = (α e).toLinearMap (S x))

/-- Restrict the original semilinear equivalence by its actual E fixedness. -/
def semilinearRange : LinearMap.range (α e).toLinearMap ≃ₛₗ[σ.toRingHom]
    LinearMap.range (α e).toLinearMap :=
  SemilinearRangeRestrictionR2.restrictEquiv (α e).toLinearMap σ S
    (fun x => (hE x).symm)

theorem semilinearRange_apply (x : LinearMap.range (α e).toLinearMap) :
    (semilinearRange ρ α e σ S hE x : V) = S (x : V) := rfl

theorem correctedRange_semilinear_return (c : K)
    (hD : ∀ x, S ((D : Module.End K V) x) = c • (D : Module.End K V) (S x))
    (hB : ∀ x, S ((actingUnit ρ α B : Module.End K V) x) =
      (actingUnit ρ α B : Module.End K V) (S x))
    (x : LinearMap.range (α e).toLinearMap) :
    semilinearRange ρ α e σ S hE
        (((correctedRange ρ α D B hinner e).val : Module.End K (LinearMap.range (α e).toLinearMap)) x) =
      c • ((correctedRange ρ α D B hinner e).val : Module.End K (LinearMap.range (α e).toLinearMap))
        (semilinearRange ρ α e σ S hE x) := by
  apply Subtype.ext
  change S ((corrected ρ α D B : Module.End K V) (x : V)) =
    c • (corrected ρ α D B : Module.End K V) (S (x : V))
  exact corrected_semilinear_return ρ α D B σ.toRingHom S.toLinearMap c hD hB (x : V)

theorem semilinearRange_group_return
    (hS : ∀ g x, S (ρ g x) = ρ g (S x)) (g : G)
    (x : LinearMap.range (α e).toLinearMap) :
    semilinearRange ρ α e σ S hE ((α e).range.toRepresentation g x) =
      (α e).range.toRepresentation g (semilinearRange ρ α e σ S hE x) := by
  apply Subtype.ext
  exact hS g (x : V)
end Correction

end Feit.HeckeBlockRangeCorrectionR14
