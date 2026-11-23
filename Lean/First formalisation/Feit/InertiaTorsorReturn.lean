import Feit.ExtensionGaloisCocycle
import Feit.InertiaMultiplicityDetector

/-!
# The inertia homomorphism and return to the chosen extension

When inertia fixes the quotient lines, the actual displacement cocycle of
the ordinary extension torsor is a homomorphism. Its translations on the
modular extension torsor preserve actual reduction multiplicities. Odd total
multiplicity therefore kills this homomorphism and fixes the original chosen
ordinary extension. This isolates the last group-action step of both integral
extension-field detectors. No modular representation, decomposition-map or
arithmetic unramifiedness theorem is asserted by this generic adapter.
-/

noncomputable section
namespace Feit.InertiaTorsorReturn

open scoped BigOperators

variable {I L Y T : Type*} [CommGroup I] [CommGroup L]
  [Torsor L Y] [Torsor L T] [Fintype T]

/-- Triviality of the literal action on quotient lines turns semilinear
compatibility into compatibility with the identity line action. -/
theorem compatible_trivial_of_fixed_lines
    (u : I →* MulAut L) (v : I →* Equiv.Perm Y)
    (h : ExtensionGaloisCocycle.Compatible u v)
    (hfixed : ∀ (σ : I) (l : L), u σ l = l) :
    ExtensionGaloisCocycle.Compatible (1 : I →* MulAut L) v := by
  intro σ l y
  simpa only [MonoidHom.one_apply, MulAut.one_apply, hfixed] using h σ l y

/-- Actual displacement of the chosen extension, with multiplicativity
derived from the previously proved crossed-cocycle identity. -/
def inertiaTwistHom (v : I →* Equiv.Perm Y)
    (h : ExtensionGaloisCocycle.Compatible (1 : I →* MulAut L) v) (y : Y) : I →* L where
  toFun := ExtensionGaloisCocycle.displacement v y
  map_one' := ExtensionGaloisCocycle.displacement_one v y
  map_mul' σ τ := by
    simpa only [MonoidHom.one_apply, MulAut.one_apply] using
      ExtensionGaloisCocycle.displacement_cocycle (1 : I →* MulAut L) v h y σ τ

@[simp] theorem inertiaTwistHom_apply (v : I →* Equiv.Perm Y)
    (h : ExtensionGaloisCocycle.Compatible (1 : I →* MulAut L) v) (y : Y) (σ : I) :
    inertiaTwistHom v h y σ = ExtensionGaloisCocycle.displacement v y σ := rfl

theorem inertiaTwistHom_smul (v : I →* Equiv.Perm Y)
    (h : ExtensionGaloisCocycle.Compatible (1 : I →* MulAut L) v) (y : Y) (σ : I) :
    inertiaTwistHom v h y σ • y = v σ y :=
  ExtensionGaloisCocycle.displacement_smul v y σ

/-- The displacement homomorphism vanishes because its image preserves
odd total multiplicity on the genuine modular extension torsor. -/
theorem inertiaTwistHom_eq_one
    (hL : IsPGroup 2 L) (v : I →* Equiv.Perm Y)
    (h : ExtensionGaloisCocycle.Compatible (1 : I →* MulAut L) v)
    (y : Y) (w : T → ℤ)
    (hinv : ∀ σ t, w (ExtensionGaloisCocycle.displacement v y σ • t) = w t)
    (hsum : Odd (∑ t, w t)) : inertiaTwistHom v h y = 1 :=
  InertiaMultiplicityDetector.hom_eq_one_of_odd_int_sum hL (inertiaTwistHom v h y)
    w hinv hsum

/-- Inertia fixes this chosen extension; no replacement extension is chosen. -/
theorem chosen_extension_fixed
    (hL : IsPGroup 2 L) (v : I →* Equiv.Perm Y)
    (h : ExtensionGaloisCocycle.Compatible (1 : I →* MulAut L) v)
    (y : Y) (w : T → ℤ)
    (hinv : ∀ σ t, w (ExtensionGaloisCocycle.displacement v y σ • t) = w t)
    (hsum : Odd (∑ t, w t)) : ∀ σ : I, v σ y = y := by
  intro σ
  apply (ExtensionGaloisCocycle.fixed_iff_displacement_one v y σ).mpr
  exact InertiaMultiplicityDetector.hom_apply_eq_one_of_odd_int_sum hL
    (inertiaTwistHom v h y) w hinv hsum σ

/-- The source-facing semilinear version retains the actual line action
and the explicit fact that inertia fixes those lines. -/
theorem chosen_extension_fixed_of_fixed_lines
    (hL : IsPGroup 2 L) (u : I →* MulAut L) (v : I →* Equiv.Perm Y)
    (h : ExtensionGaloisCocycle.Compatible u v)
    (hfixed : ∀ (σ : I) (l : L), u σ l = l)
    (y : Y) (w : T → ℤ)
    (hinv : ∀ σ t, w (ExtensionGaloisCocycle.displacement v y σ • t) = w t)
    (hsum : Odd (∑ t, w t)) : ∀ σ : I, v σ y = y :=
  chosen_extension_fixed hL v (compatible_trivial_of_fixed_lines u v h hfixed)
    y w hinv hsum

theorem chosen_extension_fixed_of_odd_nat_sum
    (hL : IsPGroup 2 L) (u : I →* MulAut L) (v : I →* Equiv.Perm Y)
    (h : ExtensionGaloisCocycle.Compatible u v)
    (hfixed : ∀ (σ : I) (l : L), u σ l = l)
    (y : Y) (w : T → ℕ)
    (hinv : ∀ σ t, w (ExtensionGaloisCocycle.displacement v y σ • t) = w t)
    (hsum : Odd (∑ t, w t)) : ∀ σ : I, v σ y = y := by
  apply chosen_extension_fixed_of_fixed_lines hL u v h hfixed y (fun t => (w t : ℤ))
  · intro σ t
    rw [hinv]
  · simpa only [Nat.cast_sum] using (hsum.natCast (R := ℤ))

end Feit.InertiaTorsorReturn
