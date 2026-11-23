import Feit.NormalInductionCriterion
import Mathlib.GroupTheory.Index

/-!
# The published Ladisch replacement, as an explicit background input

This is the invariant-character specialization over Q of Ladisch, Journal of
Algebra 457 (2016), Theorem A and Corollary B (pp. 47--48), together with the
geometry in Proposition C and its following observation (pp. 48--49).
The exact local source and scope are recorded in ladisch-replacement-source-review.json.

The record contains actual finite groups, a quotient isomorphism, actual
ordinary irreducible trace characters and correspondences at every quotient
subgroup. Compatibility is expressed by equalities of actual finite sums of
characters, not by an unnamed character-triple-equivalence proposition.
For the invariant specialization, the positive irreducible basis is obtained
from Corollary B's lattice isometry by normalizing the bottom rank-one sign;
positive homogeneous restrictions force all remaining signs to be positive.
This reviewed consequence is part of the named input, not a proved theorem here.

There is no axiom or asserted inhabitant of this input. In particular it does
not assume a proper subgroup with a larger character field, or any Feit
conclusion. Proposition C's Galois compatibility over Q(nu) is not promoted
to compatibility over Q. The latter is used only through Corollary B.
-/

noncomputable section
namespace Feit.LadischReplacement

open Feit.NormalInductionCriterion

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]

/-- Literal invariance of a normal subgroup's ordinary trace character. -/
def IsInvariant (N : Subgroup G) [N.Normal]
    (θ : OrdinaryIrreducibleCharacter N) : Prop :=
  ∀ g n, θ.character (normalConjugation N g n) = θ.character n

/-- The actual intermediate subgroup above a subgroup of the quotient. -/
def preimage (N : Subgroup G) [N.Normal] (Q : Subgroup (G ⧸ N)) : Subgroup G :=
  Q.comap (QuotientGroup.mk' N)

omit [Finite G] in
theorem le_preimage (N : Subgroup G) [N.Normal] (Q : Subgroup (G ⧸ N)) :
    N ≤ preimage N Q := QuotientGroup.le_comap_mk' N Q

omit [Finite G] in
theorem preimage_index (N : Subgroup G) [N.Normal] (Q : Subgroup (G ⧸ N)) :
    (preimage N Q).index = Q.index :=
  Q.index_comap_of_surjective (QuotientGroup.mk'_surjective N)

/-- Irreducible trace functions above the specified normal character. -/
def Characters (N : Subgroup G) [N.Normal] (θ : OrdinaryIrreducibleCharacter N)
    (Q : Subgroup (G ⧸ N)) :=
  IrrAbove (Subgroup.inclusion (le_preimage N Q)) (Irr.ofOrdinary θ)

/-- Evaluate a virtual character as an actual finite integral combination. -/
def virtualValue {X H : Type*} [Group H] (f : X → Irr H) (a : X →₀ ℤ) : H → ℂ :=
  fun h => a.sum (fun χ n => (n : ℂ) * f χ h)

@[simp]
theorem virtualValue_single {X H : Type*} [Group H] (f : X → Irr H)
    (χ : X) (n : ℤ) : virtualValue f (Finsupp.single χ n) = fun h => (n : ℂ) * f χ h := by
  classical
  funext h
  simp [virtualValue]

/-- Literal induction between two nested subgroups, with the smaller group
identified with its subgroup inside the larger group. -/
def induceBetween (H L : Subgroup G) (h : H ≤ L) (f : H → ℂ) : L → ℂ :=
  inducedCharacterFunction (H.subgroupOf L)
    (fun x => f (Subgroup.subgroupOfEquivOfLe h x))

variable (Z₀ : Subgroup G) [Z₀.Normal] (η₀ : OrdinaryIrreducibleCharacter Z₀)
  (Z : Subgroup A) [Z.Normal] (η : OrdinaryIrreducibleCharacter Z)

/-- Source-shaped replacement data for an invariant ordinary character.
All character operations below are evaluated as actual complex functions. -/
structure Data where
  quotientEquiv : A ⧸ Z ≃* G ⧸ Z₀
  eta_invariant : IsInvariant Z η
  eta_field : η.field = η₀.field
  correspondence : ∀ Q : Subgroup (G ⧸ Z₀),
    Characters Z₀ η₀ Q ≃ Characters Z η (Q.comap quotientEquiv.toMonoidHom)
  preserves_field : ∀ Q χ, (correspondence Q χ).val.field = χ.val.field
  preserves_inner : ∀ Q (a b : Characters Z₀ η₀ Q →₀ ℤ),
    characterInnerProduct (virtualValue (fun χ : Characters Z₀ η₀ Q => χ.val) a)
      (virtualValue (fun χ : Characters Z₀ η₀ Q => χ.val) b) =
      characterInnerProduct (virtualValue (fun χ => (correspondence Q χ).val) a)
        (virtualValue (fun χ => (correspondence Q χ).val) b)
  preserves_restriction : ∀ (Q R : Subgroup (G ⧸ Z₀)) (h : Q ≤ R)
      (a : Characters Z₀ η₀ Q →₀ ℤ) (b : Characters Z₀ η₀ R →₀ ℤ),
    (∀ x : preimage Z₀ Q, virtualValue (fun χ : Characters Z₀ η₀ Q => χ.val) a x =
      virtualValue (fun χ : Characters Z₀ η₀ R => χ.val) b
        (Subgroup.inclusion (Subgroup.comap_mono h) x)) ↔
    (∀ x : preimage Z (Q.comap quotientEquiv.toMonoidHom),
      virtualValue (fun χ => (correspondence Q χ).val) a x =
      virtualValue (fun χ => (correspondence R χ).val) b
        (Subgroup.inclusion (Subgroup.comap_mono (Subgroup.comap_mono h)) x))
  preserves_induction : ∀ (Q R : Subgroup (G ⧸ Z₀)) (h : Q ≤ R)
      (a : Characters Z₀ η₀ Q →₀ ℤ) (b : Characters Z₀ η₀ R →₀ ℤ),
    induceBetween (preimage Z₀ Q) (preimage Z₀ R) (Subgroup.comap_mono h)
      (virtualValue (fun χ : Characters Z₀ η₀ Q => χ.val) a) =
        virtualValue (fun χ : Characters Z₀ η₀ R => χ.val) b ↔
    induceBetween (preimage Z (Q.comap quotientEquiv.toMonoidHom))
      (preimage Z (R.comap quotientEquiv.toMonoidHom))
      (Subgroup.comap_mono (Subgroup.comap_mono h))
      (virtualValue (fun χ => (correspondence Q χ).val) a) =
        virtualValue (fun χ => (correspondence R χ).val) b
  C : Subgroup A
  [normal_C : C.Normal]
  cyclic_C : IsCyclic C
  C_le_Z : C ≤ Z
  nu : OrdinaryIrreducibleCharacter C
  nu_linear : nu.degree = 1
  nu_faithful : Function.Injective nu.representation
  eta_induced : η.character = inducedCharacterFunction (C.subgroupOf Z)
    (fun x => nu.character (Subgroup.subgroupOfEquivOfLe C_le_Z x))
  V : Subgroup A
  mem_V_iff : ∀ a : A, a ∈ V ↔
    ∀ x : C, nu.character (normalConjugation C a x) = nu.character x
  V_eq_centralizer : V = Subgroup.centralizer (C : Set A)
  V_sup_Z : V ⊔ Z = ⊤
  V_inf_Z : V ⊓ Z = C

attribute [instance] Data.normal_C

namespace Data

variable {Z₀ η₀ Z η} (D : Data Z₀ η₀ Z η)

/-- Normality of the inertia group follows from its literal centralizer
description and normality of the cyclic subgroup. -/
theorem normal_V : D.V.Normal := by
  rw [D.V_eq_centralizer]
  infer_instance

theorem C_le_V : D.C ≤ D.V := by
  rw [← D.V_inf_Z]
  exact inf_le_left

theorem central_C (x : D.C) :
    Subgroup.inclusion D.C_le_V x ∈ Subgroup.center D.V := by
  apply Subgroup.mem_center_iff.mpr
  intro v
  apply Subtype.ext
  have hv : (v : A) ∈ Subgroup.centralizer (D.C : Set A) := by
    rw [← D.V_eq_centralizer]
    exact v.property
  exact (Subgroup.mem_centralizer_iff.mp hv x x.property).symm

/-- Equality of the two actual intermediate subgroup indices is derived
from the quotient isomorphism, not included as a background assumption. -/
theorem intermediate_index (Q : Subgroup (G ⧸ Z₀)) :
    (preimage Z (Q.comap D.quotientEquiv.toMonoidHom)).index =
      (preimage Z₀ Q).index := by
  rw [preimage_index, preimage_index]
  exact Q.index_comap_of_surjective D.quotientEquiv.surjective

theorem intermediate_proper_iff (Q : Subgroup (G ⧸ Z₀)) :
    preimage Z (Q.comap D.quotientEquiv.toMonoidHom) ≠ ⊤ ↔ preimage Z₀ Q ≠ ⊤ := by
  apply not_congr
  rw [← Subgroup.index_eq_one, ← Subgroup.index_eq_one, D.intermediate_index]

/-- The published correspondence preserves homogeneous restrictions of
actual irreducibles, including their exact multiplicity. -/
theorem homogeneous_restriction_iff
    (Q R : Subgroup (G ⧸ Z₀)) (h : Q ≤ R)
    (θ : Characters Z₀ η₀ Q) (χ : Characters Z₀ η₀ R) (m : ℕ) :
    (∀ x : preimage Z₀ Q, (m : ℂ) * θ.val x =
      χ.val (Subgroup.inclusion (Subgroup.comap_mono h) x)) ↔
    (∀ x : preimage Z (Q.comap D.quotientEquiv.toMonoidHom),
      (m : ℂ) * (D.correspondence Q θ).val x =
      (D.correspondence R χ).val
        (Subgroup.inclusion (Subgroup.comap_mono (Subgroup.comap_mono h)) x)) := by
  have hp := D.preserves_restriction Q R h (Finsupp.single θ (m : ℤ)) (Finsupp.single χ 1)
  have hQ := virtualValue_single (fun x : Characters Z₀ η₀ Q => x.val) θ (m : ℤ)
  have hR := virtualValue_single (fun x : Characters Z₀ η₀ R => x.val) χ 1
  rw [hQ, hR, virtualValue_single, virtualValue_single] at hp
  simpa only [Int.cast_natCast, Int.cast_one, one_mul] using hp

/-- Compatibility with induction specializes to actual irreducible traces. -/
theorem induction_iff (Q R : Subgroup (G ⧸ Z₀)) (h : Q ≤ R)
    (θ : Characters Z₀ η₀ Q) (χ : Characters Z₀ η₀ R) :
    induceBetween (preimage Z₀ Q) (preimage Z₀ R) (Subgroup.comap_mono h)
      (θ.val : preimage Z₀ Q → ℂ) = (χ.val : preimage Z₀ R → ℂ) ↔
    induceBetween (preimage Z (Q.comap D.quotientEquiv.toMonoidHom))
      (preimage Z (R.comap D.quotientEquiv.toMonoidHom))
      (Subgroup.comap_mono (Subgroup.comap_mono h))
      ((D.correspondence Q θ).val : _ → ℂ) = ((D.correspondence R χ).val : _ → ℂ) := by
  have hp := D.preserves_induction Q R h (Finsupp.single θ 1) (Finsupp.single χ 1)
  have hQ := virtualValue_single (fun x : Characters Z₀ η₀ Q => x.val) θ 1
  have hR := virtualValue_single (fun x : Characters Z₀ η₀ R => x.val) χ 1
  rw [hQ, hR, virtualValue_single, virtualValue_single] at hp
  simpa only [Int.cast_one, one_mul] using hp

end Data
end Feit.LadischReplacement

namespace Feit

/-- The invariant-character specialization of the published replacement
theorem. `Fin n` merely fixes a universe-small carrier for the finite group;
its group structure is quantified as actual data. No inhabitant is asserted. -/
def LadischReplacementInput (G : Type) [Group G] [Finite G] : Prop :=
  ∀ (Z₀ : Subgroup G) [Z₀.Normal] (η₀ : OrdinaryIrreducibleCharacter Z₀),
    LadischReplacement.IsInvariant Z₀ η₀ →
    ∃ (n : ℕ) (groupA : Group (Fin n)), letI := groupA
      ∃ (Z : Subgroup (Fin n)) (normalZ : Z.Normal), letI := normalZ
        ∃ η : OrdinaryIrreducibleCharacter Z,
          Nonempty (LadischReplacement.Data Z₀ η₀ Z η)

end Feit
