import Feit.SkewFixedPointAction

/-!
# Equivariant identification of the skew fixed-point action

Round08 `red:skew-levi`, the group-level action after
`red:skew-fixed-points` and `red:skew-relations`.
The action is constructed from the actual cyclic extension. Its generator
and subgroup coordinate formulas are proved from the given relations.
This file does not assert the algebraic/geometric or character conclusion.
-/

noncomputable section
namespace Feit.SkewFixedPointAction.Data

open SkewFixedPoints CyclicQuotientActionExtension

variable {B X : Type*} [Group B] [Group X]
variable {H : Subgroup B} [H.Normal] {a : B} {r : ℕ}
variable (D : Data (X := X) H a r)

/-- The source's sigma is the actual action of the generator power. -/
abbrev sigma : MulAut X := D.K (powerElement H a)

abbrev skewGroup := fixedSubgroup (skewF r D.sigma D.ψ)

def skewEquiv : fixedSubgroup D.F ≃* D.skewGroup :=
  fixedPointEquiv r D.sigma D.ψ D.F D.power

@[simp] theorem skewEquiv_apply (x : fixedSubgroup D.F) (i : Fin (r + 1)) :
    (D.skewEquiv x).val i = D.ψ^[i.val] x.val := rfl

@[simp] theorem skewEquiv_symm_apply (x : D.skewGroup) :
    (D.skewEquiv.symm x).val = x.val 0 := rfl

/-- The actual B action on the skew fixed-point group. -/
def skewAction : B →* MulAut D.skewGroup :=
  (MulAut.congr D.skewEquiv).toMonoidHom.comp D.fixedAction

theorem skewAction_apply (b : B) (x : D.skewGroup) :
    D.skewAction b x = D.skewEquiv (D.fixedAction b (D.skewEquiv.symm x)) := rfl

/-- The fixed-point isomorphism respects every element of B. -/
theorem skewEquiv_equivariant (b : B) (x : fixedSubgroup D.F) :
    D.skewAction b (D.skewEquiv x) = D.skewEquiv (D.fixedAction b x) := by
  rw [D.skewAction_apply, D.skewEquiv.symm_apply_apply]

theorem psi_iterate_K (n : ℕ) (h : H) (x : X) :
    D.ψ^[n] (D.K h x) = D.K ((conjugationAction H a ^ n) h) (D.ψ^[n] x) := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, D.conjugation, ih, pow_succ]
    rfl

/-- The coordinate action is literally K applied to a^j h a^-j. -/
theorem skewAction_subgroup_coordinate (h : H) (x : D.skewGroup) (i : Fin (r + 1)) :
    (D.skewAction h x).val i =
      D.K (conjugationAction H (a ^ i.val) h) (x.val i) := by
  rw [D.skewAction_apply, D.fixedAction_subgroup, D.skewEquiv_apply,
    D.fixedK_apply, D.skewEquiv_symm_apply, D.psi_iterate_K]
  rw [map_pow]
  rw [fixed_coordinates r D.sigma D.ψ x i]

/-- At each non-last coordinate, the generator is the left shift. -/
theorem skewAction_generator_castSucc (x : D.skewGroup) (i : Fin r) :
    (D.skewAction a x).val i.castSucc = x.val i.succ := by
  rw [D.skewAction_apply, D.fixedAction_generator, D.skewEquiv_apply,
    D.fixedGenerator_apply, D.skewEquiv_symm_apply,
    fixed_coordinates r D.sigma D.ψ x i.succ]
  rfl

/-- The wraparound coordinate retains sigma=K(a^r), including nonsplit powers. -/
theorem skewAction_generator_last (x : D.skewGroup) :
    (D.skewAction a x).val (Fin.last r) = D.sigma (x.val 0) := by
  rw [D.skewAction_apply, D.fixedAction_generator, D.skewEquiv_apply,
    D.fixedGenerator_apply, D.skewEquiv_symm_apply]
  change D.ψ^[r] (D.ψ (x.val 0)) = D.sigma (x.val 0)
  rw [← Function.iterate_succ_apply, D.power]
  exact congrArg D.sigma (first_mem_fixed r D.sigma D.ψ D.F D.power x)

/-- The whole coordinate formula for the generator, with no assumed rotation action. -/
theorem skewAction_generator_coordinates (x : D.skewGroup) :
    (D.skewAction a x).val =
      Fin.lastCases (D.sigma (x.val 0)) (fun i => x.val i.succ) := by
  funext i
  cases i using Fin.lastCases with
  | last => simpa using D.skewAction_generator_last x
  | cast i => simpa using D.skewAction_generator_castSucc x i

/-- The generator-power relation holds in the constructed skew action. -/
theorem skewAction_generator_power :
    D.skewAction a ^ (r + 1) = D.skewAction (powerElement H a) := by
  have hp := (D.skewAction.map_pow a (orderOf (QuotientGroup.mk' H a))).symm
  change D.skewAction a ^ orderOf (QuotientGroup.mk' H a) =
    D.skewAction (powerElement H a) at hp
  simpa only [D.order_eq] using hp

/-- Identification with an independently given action requires only its
literal restrictions to H and a, not any desired skew formulas. -/
theorem skewEquiv_equivariant_given (act : B →* MulAut (fixedSubgroup D.F))
    (hH : act.comp H.subtype = D.fixedK) (ha : act a = D.fixedGenerator)
    (b : B) (x : fixedSubgroup D.F) :
    D.skewAction b (D.skewEquiv x) = D.skewEquiv (act b x) := by
  rw [D.skewEquiv_equivariant, D.fixedAction_eq act hH ha]

/-- An inner action on the fixed group becomes conjugation by its literal
orbit tuple, as required for the manuscript's elements of M. -/
theorem skewAction_subgroup_eq_conj (h : H) (m : fixedSubgroup D.F)
    (hK : ∀ x : fixedSubgroup D.F, D.K h x.val = m.val * x.val * m.val⁻¹) :
    D.skewAction h = MulAut.conj (D.skewEquiv m) := by
  have hk : D.fixedK h = MulAut.conj m := by
    ext x
    exact hK x
  apply MulEquiv.ext
  intro x
  rw [D.skewAction_apply, D.fixedAction_subgroup, hk]
  change D.skewEquiv (m * D.skewEquiv.symm x * m⁻¹) =
    D.skewEquiv m * x * (D.skewEquiv m)⁻¹
  rw [map_mul, map_mul, map_inv, D.skewEquiv.apply_symm_apply]

/-- An element of the zero-action subgroup acts trivially on every skew
fixed point. In particular this applies to the entire specified C. -/
theorem skewAction_subgroup_eq_one (h : H)
    (hK : ∀ x : fixedSubgroup D.F, D.K h x.val = x.val) : D.skewAction h = 1 := by
  have hk : D.fixedK h = 1 := by
    ext x
    exact hK x
  apply MulEquiv.ext
  intro x
  rw [D.skewAction_apply, D.fixedAction_subgroup, hk]
  exact D.skewEquiv.apply_symm_apply x

end Feit.SkewFixedPointAction.Data
