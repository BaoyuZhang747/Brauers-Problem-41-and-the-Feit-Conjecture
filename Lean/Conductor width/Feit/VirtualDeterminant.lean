import Feit.OrdinaryTwistDeterminant

/-!
# Determinants of actual integral virtual ordinary characters

An integral virtual character is a finite integral combination of actual
irreducible trace functions. Orthogonality recovers its coefficients from
its values, so the determinant below does not depend on an expression for
the virtual trace. Scalar twisting satisfies the degree-dependent determinant
formula, including virtual degree one as used in `exc:virtual-determinant`.
-/

noncomputable section
open scoped BigOperators Classical

namespace Feit

/-- The integral character lattice with its actual irreducible trace basis. -/
abbrev VirtualCharacter (G : Type*) [Group G] := Irr G →₀ ℤ

namespace VirtualCharacter

variable {G : Type*} [Group G]

/-- The literal integral linear combination of complex trace functions. -/
def character (v : VirtualCharacter G) : G → ℂ :=
  fun g => v.sum fun χ n => (n : ℂ) * χ g

/-- Virtual dimension, allowed to be negative. -/
def degree (v : VirtualCharacter G) : ℤ :=
  v.sum fun χ n => n * (χ.degree : ℤ)

/-- The product of irreducible determinants with their integral exponents. -/
def determinant (v : VirtualCharacter G) : G →* ℂˣ :=
  v.prod fun χ n => χ.determinant ^ n

/-- Tensoring the virtual character with an actual one-dimensional character. -/
def twist (v : VirtualCharacter G) (ℓ : G →* ℂˣ) : VirtualCharacter G :=
  v.mapDomain fun χ => χ.twist ℓ

@[simp] theorem character_zero : character (0 : VirtualCharacter G) = 0 := by
  funext g
  simp [character]

@[simp] theorem character_single (χ : Irr G) (n : ℤ) :
    character (Finsupp.single χ n) = fun g => (n : ℂ) * χ g := by
  classical
  funext g
  simp [character]

@[simp] theorem character_add (v w : VirtualCharacter G) :
    character (v + w) = character v + character w := by
  funext g
  exact Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])

@[simp] theorem degree_zero : degree (0 : VirtualCharacter G) = 0 := by
  simp [degree]

@[simp] theorem degree_single (χ : Irr G) (n : ℤ) :
    degree (Finsupp.single χ n) = n * (χ.degree : ℤ) := by
  classical
  simp [degree]

@[simp] theorem degree_add (v w : VirtualCharacter G) :
    degree (v + w) = degree v + degree w :=
  Finsupp.sum_add_index' (by simp) (by intros; exact add_mul _ _ _)

@[simp] theorem determinant_zero : determinant (0 : VirtualCharacter G) = 1 := by
  simp [determinant]

@[simp] theorem determinant_single (χ : Irr G) (n : ℤ) :
    determinant (Finsupp.single χ n) = χ.determinant ^ n := by
  classical
  exact Finsupp.prod_single_index (by ext g; simp)

@[simp] theorem determinant_add (v w : VirtualCharacter G) :
    determinant (v + w) = determinant v * determinant w := by
  apply Finsupp.prod_add_index'
  · intro χ; ext g; simp
  · intro χ m n; ext g; simp [zpow_add]

@[simp] theorem determinant_neg (v : VirtualCharacter G) :
    determinant (-v) = (determinant v)⁻¹ := by
  have h := determinant_add v (-v)
  rw [add_neg_cancel, determinant_zero] at h
  apply MonoidHom.ext
  intro g
  have hg := congrArg (fun f : G →* ℂˣ => f g) h
  exact eq_inv_of_mul_eq_one_right hg.symm

@[simp] theorem twist_zero (ℓ : G →* ℂˣ) : twist (0 : VirtualCharacter G) ℓ = 0 := by
  simp [twist]

@[simp] theorem twist_single (χ : Irr G) (n : ℤ) (ℓ : G →* ℂˣ) :
    twist (Finsupp.single χ n) ℓ = Finsupp.single (χ.twist ℓ) n := by
  classical
  simp [twist]

@[simp] theorem twist_add (v w : VirtualCharacter G) (ℓ : G →* ℂˣ) :
    twist (v + w) ℓ = twist v ℓ + twist w ℓ := by
  exact Finsupp.mapDomain_add

@[simp] theorem degree_twist (v : VirtualCharacter G) (ℓ : G →* ℂˣ) :
    degree (twist v ℓ) = degree v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single χ n => simp

theorem character_twist (v : VirtualCharacter G) (ℓ : G →* ℂˣ) (g : G) :
    character (twist v ℓ) g = (ℓ g : ℂ) * character v g := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw, mul_add]
  | single χ n => simp [mul_left_comm]

variable [Finite G]

/-- The determinant twisting law for arbitrary integral virtual degree. -/
theorem determinant_twist (v : VirtualCharacter G) (ℓ : G →* ℂˣ) :
    determinant (twist v ℓ) = ℓ ^ degree v * determinant v := by
  induction v using Finsupp.induction_linear with
  | zero => ext g; simp
  | add v w hv hw =>
    rw [twist_add, determinant_add, hv, hw, degree_add, determinant_add]
    apply MonoidHom.ext
    intro g
    simp [zpow_add, mul_mul_mul_comm]
  | single χ n =>
    simp only [twist_single, determinant_single, Irr.determinant_twist,
      degree_single]
    apply MonoidHom.ext
    intro g
    simp only [MonoidHom.zpow_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, mul_zpow]
    rw [← zpow_natCast (ℓ g) χ.degree, ← zpow_mul, mul_comm (χ.degree : ℤ) n]

/-- The degree-one correction used in the virtual determinant argument. -/
theorem determinant_twist_of_degree_one (v : VirtualCharacter G)
    (hv : degree v = 1) (ℓ : G →* ℂˣ) :
    determinant (twist v ℓ) = ℓ * determinant v := by
  rw [determinant_twist, hv]
  ext g
  simp

private theorem inner_add (θ f g : G → ℂ) :
    characterInnerProduct θ (f + g) =
      characterInnerProduct θ f + characterInnerProduct θ g := by
  classical
  unfold characterInnerProduct
  simp [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

private theorem inner_smul (θ f : G → ℂ) (z : ℂ) :
    characterInnerProduct θ (fun g => z * f g) = z * characterInnerProduct θ f := by
  classical
  unfold characterInnerProduct
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

private theorem inner_irreducible (χ ψ : Irr G) :
    characterInnerProduct (ψ : G → ℂ) (χ : G → ℂ) =
      if χ = ψ then (1 : ℂ) else 0 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let : Representation.IsIrreducible χ.realization.representation := χ.realization.irreducible
  let : Representation.IsIrreducible ψ.realization.representation := ψ.realization.irreducible
  have hi := Representation.char_orthonormal χ.realization.representation ψ.realization.representation
  change characterInnerProduct ψ.realization.character χ.realization.character = _ at hi
  rw [← Feit.character_eq_iff_nonempty_representationEquiv
    ψ.realization.representation χ.realization.representation] at hi
  have heq : ψ.realization.representation.character = χ.realization.representation.character ↔
      χ = ψ := by
    change ψ.realization.character = χ.realization.character ↔ χ = ψ
    rw [Irr.realization_character, Irr.realization_character]
    exact Subtype.val_inj.trans eq_comm
  simpa only [Irr.realization_character, heq] using hi

/-- Orthogonality recovers each integral coefficient from the actual values. -/
theorem coefficient_eq_pairing (v : VirtualCharacter G) (χ : Irr G) :
    characterInnerProduct (χ : G → ℂ) (character v) = (v χ : ℂ) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp [characterInnerProduct]
  | add v w hv hw => rw [character_add, inner_add, hv, hw]; simp
  | single ψ n =>
    rw [character_single, inner_smul, inner_irreducible]
    by_cases h : ψ = χ
    · subst ψ; simp
    · simp [h, Ne.symm h]

/-- Two integral virtual expressions with the same trace values are equal. -/
theorem character_injective : Function.Injective (character (G := G)) := by
  intro v w h
  ext χ
  have he := congrArg (characterInnerProduct (χ : G → ℂ)) h
  rw [coefficient_eq_pairing, coefficient_eq_pairing] at he
  exact_mod_cast he

theorem determinant_eq_of_character_eq {v w : VirtualCharacter G}
    (h : character v = character w) : determinant v = determinant w :=
  congrArg determinant (character_injective h)

end VirtualCharacter
end Feit
