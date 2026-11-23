import Feit.SkewFixedPoints
import Feit.CyclicQuotientActionExtension

/-!
# The actual finite-group action on fixed points in the skew construction

This implements the group-level action in round08 `red:skew-levi`.
The hypotheses are the given endomorphisms and conjugation/power relations.
Invertibility on fixed points and the action of the whole cyclic extension
are proved, retaining the actual power of the chosen generator in H.
No algebraicity, Steinberg, variety or character-theoretic conclusion is claimed.
-/

noncomputable section
namespace Feit.SkewFixedPointAction

open SkewFixedPoints CyclicQuotientActionExtension

variable {B X : Type*} [Group B] [Group X]

/-- The literal action data and relations assumed in the source lemma. -/
structure Data (H : Subgroup B) [H.Normal] (a : B) (r : ℕ) where
  F : X →* X
  ψ : X →* X
  K : H →* MulAut X
  commute_K : ∀ h x, F (K h x) = K h (F x)
  commute_ψ : ∀ x, F (ψ x) = ψ (F x)
  conjugation : ∀ h x, ψ (K h x) = K (conjugationAction H a h) (ψ x)
  order_eq : orderOf (QuotientGroup.mk' H a) = r + 1
  power : ∀ x, ψ^[r + 1] x = K (powerElement H a) (F x)
  generates : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤

namespace Data
variable {H : Subgroup B} [H.Normal] {a : B} {r : ℕ}
variable (D : Data (X := X) H a r)

/-- Restrict each given algebraic automorphism to the actual fixed group. -/
def fixedK : H →* MulAut (fixedSubgroup D.F) where
  toFun h :=
    { toFun := fun x => ⟨D.K h x, by
        change D.F (D.K h x) = D.K h x
        rw [D.commute_K, x.property]; rfl⟩
      invFun := fun x => ⟨(D.K h).symm x, by
        change D.F ((D.K h).symm x) = (D.K h).symm x
        apply (D.K h).injective
        rw [← D.commute_K, MulEquiv.apply_symm_apply, x.property]; rfl⟩
      left_inv := fun x => Subtype.ext ((D.K h).symm_apply_apply x)
      right_inv := fun x => Subtype.ext ((D.K h).apply_symm_apply x)
      map_mul' := fun x y => Subtype.ext ((D.K h).map_mul x y) }
  map_one' := by ext x; exact congrArg (fun f : MulAut X => f x.val) D.K.map_one
  map_mul' h k := by ext x; exact congrArg (fun f : MulAut X => f x.val) (D.K.map_mul h k)

@[simp] theorem fixedK_apply (h : H) (x : fixedSubgroup D.F) :
    (D.fixedK h x).val = D.K h x.val := rfl

/-- The endomorphism induced by psi before its invertibility is proved. -/
def fixedPsi : fixedSubgroup D.F →* fixedSubgroup D.F where
  toFun x := ⟨D.ψ x, by
    change D.F (D.ψ x) = D.ψ x
    rw [D.commute_ψ, x.property]; rfl⟩
  map_one' := Subtype.ext D.ψ.map_one
  map_mul' x y := Subtype.ext (D.ψ.map_mul x y)

@[simp] theorem fixedPsi_apply (x : fixedSubgroup D.F) :
    (D.fixedPsi x).val = D.ψ x.val := rfl

theorem fixedPsi_iterate (n : ℕ) (x : fixedSubgroup D.F) :
    (D.fixedPsi^[n] x).val = D.ψ^[n] x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (D.fixedPsi x)

theorem fixedPsi_power (x : fixedSubgroup D.F) :
    D.fixedPsi^[r + 1] x = D.fixedK (powerElement H a) x := by
  apply Subtype.ext
  rw [D.fixedPsi_iterate, D.power, x.property]
  rfl

/-- A positive iterate is the given invertible power action, so psi itself
is bijective on fixed points. No inverse Frobenius morphism is assumed. -/
theorem fixedPsi_bijective : Function.Bijective D.fixedPsi := by
  constructor
  · intro x y h
    apply (D.fixedK (powerElement H a)).injective
    rw [← D.fixedPsi_power x, ← D.fixedPsi_power y]
    exact congrArg (D.fixedPsi^[r]) h
  · intro x
    let y := (D.fixedK (powerElement H a)).symm x
    refine ⟨D.fixedPsi^[r] y, ?_⟩
    rw [← Function.iterate_succ_apply' D.fixedPsi r y, D.fixedPsi_power]
    exact (D.fixedK (powerElement H a)).apply_symm_apply x

def fixedGenerator : MulAut (fixedSubgroup D.F) :=
  MulEquiv.ofBijective D.fixedPsi D.fixedPsi_bijective

@[simp] theorem fixedGenerator_apply (x : fixedSubgroup D.F) :
    (D.fixedGenerator x).val = D.ψ x.val := rfl

theorem fixedGenerator_pow (n : ℕ) (x : fixedSubgroup D.F) :
    (D.fixedGenerator ^ n) x = D.fixedPsi^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    exact ih (x := D.fixedGenerator x)

/-- The genuine nonsplit relation on the fixed-point group. -/
theorem generator_power :
    D.fixedGenerator ^ orderOf (QuotientGroup.mk' H a) = D.fixedK (powerElement H a) := by
  ext x
  rw [D.order_eq, D.fixedGenerator_pow, D.fixedPsi_power]

theorem generator_conjugation :
    D.fixedK.comp (conjugationAction H a).toMonoidHom =
      (MulAut.conj D.fixedGenerator).toMonoidHom.comp D.fixedK := by
  ext h x
  have hc := D.conjugation h ((D.fixedGenerator.symm x).val)
  have hx : D.ψ ((D.fixedGenerator.symm x).val) = x.val :=
    congrArg Subtype.val (D.fixedGenerator.apply_symm_apply x)
  change D.K (conjugationAction H a h) x.val =
    D.ψ (D.K h ((D.fixedGenerator.symm x).val))
  rw [hc, hx]

/-- The action of the whole group B, constructed by cyclic-quotient descent. -/
def fixedAction : B →* MulAut (fixedSubgroup D.F) :=
  extend H a D.fixedK D.fixedGenerator D.generator_conjugation D.generates D.generator_power

@[simp] theorem fixedAction_subgroup (h : H) : D.fixedAction h = D.fixedK h :=
  extend_subgroup H a D.fixedK D.fixedGenerator D.generator_conjugation D.generates D.generator_power h

@[simp] theorem fixedAction_generator : D.fixedAction a = D.fixedGenerator :=
  extend_generator H a D.fixedK D.fixedGenerator D.generator_conjugation D.generates D.generator_power

/-- Agreement on H and the chosen generator identifies this with a given
finite-group action, such as conjugation in the manuscript's ambient A. -/
theorem fixedAction_eq (act : B →* MulAut (fixedSubgroup D.F))
    (hH : act.comp H.subtype = D.fixedK) (ha : act a = D.fixedGenerator) :
    D.fixedAction = act := by
  apply hom_ext H a D.generates
  · apply MonoidHom.ext
    intro h
    change D.fixedAction (h : B) = (act.comp H.subtype) h
    rw [D.fixedAction_subgroup]
    exact (DFunLike.congr_fun hH h).symm
  · rw [D.fixedAction_generator, ha]

end Data
end Feit.SkewFixedPointAction
