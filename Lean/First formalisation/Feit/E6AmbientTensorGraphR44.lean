import Feit.E6A5ComponentGenerationR44
import Feit.HeckeProjectiveBraidR17

/-! The graph action is inner on the FULL A5*A1 Hecke algebra before any
simple-component selection. Invertibility of the actual A5 longest word is
derived from the nonzero quadratic parameter. Its action on the A5 factor
is the checked six-letter reversal, and it commutes with the A1 factor.
Thus the prescribed ambient Gamma fixes every central element, including
the actual isotypic block projectors. No component scalar or block-stability
assumption is used. Original tensor presentation and generator actions remain
the precise model inputs. -/
noncomputable section
open scoped TensorProduct
namespace Feit.E6AmbientTensorGraphR44
open CoxeterHeckePresentationR2 TypeA5FullTwistProductR43
open Representation HeckeBlockCorrectionR14 E6A5ComponentGenerationR44

variable {K : Type*} [Field K] (q : K) (hq : q ≠ 0)

include hq in
private theorem simple_isUnit (i : Fin 5) : IsUnit (simple q i) := by
  apply HeckeProjectiveBraidR17.isUnit_of_quadratic (simple q i) q hq
  simpa only [simple, Algebra.smul_def, map_sub, map_one, mul_one] using
    generator_sq K (CoxeterMatrix.A 5) (fun _ => q) i

def deltaUnit : (TypeA K 6 q)ˣ :=
  word (fun i => (simple_isUnit q hq i).unit) longestWord

theorem deltaUnit_val : (deltaUnit q hq).val = delta q := by
  rw [deltaUnit, HeckeProjectiveBraidR17.units_word_val]
  simp only [IsUnit.unit_spec, delta]

variable {G V A : Type*} [Group G] [AddCommGroup V] [Module K V]
  [Ring A] [Algebra K A] (rho : Representation K G V)
  (alpha : A →ₐ[K] IntertwiningMap rho rho) (p : K)
  (E : TypeA K 6 q ⊗[K] TypeA K 2 p →ₐ[K] A)

def longestUnit : Aˣ := Units.map (left E).toMonoidHom (deltaUnit q hq)

theorem longestUnit_val : (longestUnit q hq p E).val = left E (delta q) := by
  change left E (deltaUnit q hq).val = _
  rw [deltaUnit_val]

theorem longest_right_commute (b : TypeA K 2 p) :
    Commute (longestUnit q hq p E).val (right E b) := by
  rw [longestUnit_val]
  change Commute (E (delta q ⊗ₜ[K] 1)) (E (1 ⊗ₜ[K] b))
  exact ((Commute.one_right (delta q)).tmul (Commute.one_left b)).map E

theorem acting_right_fixed (b : TypeA K 2 p) :
    (actingUnit rho alpha (longestUnit q hq p E)).val *
      actionMap rho alpha (right E b) *
      (actingUnit rho alpha (longestUnit q hq p E)).inv =
        actionMap rho alpha (right E b) := by
  have hc := (longest_right_commute q hq p E b).map (actionMap rho alpha)
  change (actingUnit rho alpha (longestUnit q hq p E)).val *
    actionMap rho alpha (right E b) = actionMap rho alpha (right E b) *
      (actingUnit rho alpha (longestUnit q hq p E)).val at hc
  rw [hc, mul_assoc, (actingUnit rho alpha (longestUnit q hq p E)).val_inv, mul_one]

variable (hE : Function.Surjective E) (Gamma : (Module.End K V)ˣ)
  (hleft : ∀ i : Fin 5,
    Gamma.val * actionMap rho alpha (left E (simple q i)) * Gamma.inv =
      actionMap rho alpha (left E (simple q i.rev)))
  (hright : Gamma.val * actionMap rho alpha (right E
      (generator K (CoxeterMatrix.A 1) (fun _ => p) 0)) * Gamma.inv =
    actionMap rho alpha (right E (generator K (CoxeterMatrix.A 1) (fun _ => p) 0)))

include hq hE hleft hright in
/-- Full ambient inner action, with neither factor collapsed to a scalar. -/
theorem inner_action (a : A) :
    Gamma.val * actionMap rho alpha a * Gamma.inv =
      (actingUnit rho alpha (longestUnit q hq p E)).val * actionMap rho alpha a *
        (actingUnit rho alpha (longestUnit q hq p E)).inv := by
  let F : Module.End K V →ₐ[K] Module.End K V :=
    ((LinearMap.GeneralLinearGroup.toLinearEquiv Gamma).conjAlgEquiv K).toAlgHom
  let F' : Module.End K V →ₐ[K] Module.End K V :=
    ((LinearMap.GeneralLinearGroup.toLinearEquiv
      (actingUnit rho alpha (longestUnit q hq p E))).conjAlgEquiv K).toAlgHom
  let D := (actionMap rho alpha).comp E
  have hL : F.comp ((actionMap rho alpha).comp (left E)) =
      F'.comp ((actionMap rho alpha).comp (left E)) := by
    apply hom_ext K (CoxeterMatrix.A 5) (fun _ => q)
    intro i
    exact (hleft i).trans
      (E6RawGraphInnerR43.acting_delta_conjugates rho alpha q (left E)
        (longestUnit q hq p E) (longestUnit_val q hq p E) i).symm
  have hR : F.comp ((actionMap rho alpha).comp (right E)) =
      F'.comp ((actionMap rho alpha).comp (right E)) := by
    apply hom_ext K (CoxeterMatrix.A 1) (fun _ => p)
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hright.trans (acting_right_fixed q hq rho alpha p E _).symm
  have htotal : F.comp D = F'.comp D := by
    apply Algebra.TensorProduct.ext
    · exact hL
    · exact hR
  obtain ⟨x, rfl⟩ := hE a
  exact AlgHom.congr_fun htotal x

include hq hE hleft hright in
/-- In particular, the original Gamma preserves every central block. -/
theorem central_fixed (z : A) (hz : ∀ a : A, Commute z a) :
    Gamma.val * actionMap rho alpha z * Gamma.inv = actionMap rho alpha z := by
  rw [inner_action q hq rho alpha p E hE Gamma hleft hright]
  have hc := ((hz (longestUnit q hq p E).val).symm).map (actionMap rho alpha)
  change (actingUnit rho alpha (longestUnit q hq p E)).val * actionMap rho alpha z =
    actionMap rho alpha z * (actingUnit rho alpha (longestUnit q hq p E)).val at hc
  rw [hc, mul_assoc, (actingUnit rho alpha (longestUnit q hq p E)).val_inv, mul_one]

include hq hE hleft hright in
theorem central_commute (z : A) (hz : ∀ a : A, Commute z a) :
    Commute Gamma.val (actionMap rho alpha z) := by
  change Gamma.val * actionMap rho alpha z = actionMap rho alpha z * Gamma.val
  have h := congrArg (fun u : Module.End K V => u * Gamma.val)
    (central_fixed q hq rho alpha p E hE Gamma hleft hright z hz)
  simpa only [mul_assoc, Gamma.inv_val, mul_one] using h

end Feit.E6AmbientTensorGraphR44
