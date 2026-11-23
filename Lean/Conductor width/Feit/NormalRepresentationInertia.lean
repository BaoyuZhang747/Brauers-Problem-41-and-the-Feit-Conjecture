import Mathlib.RepresentationTheory.Intertwining
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# The actual inertia subgroup of a normal representation

Membership is equivalence of the representation with its literal conjugate,
over any coefficient ring and without a character-function identification.
-/

noncomputable section
namespace Feit.NormalRepresentationInertia

variable {K G V W : Type*} [CommRing K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (N : Subgroup G) [N.Normal]
  (ρ : Representation K N V)

/-- Pullback by the actual conjugation automorphism of the normal subgroup. -/
def conjugate (g : G) : Representation K N V :=
  ρ.comp (MulAut.conjNormal g).toMonoidHom

@[simp] theorem conjugate_one : conjugate N ρ 1 = ρ := by
  ext n v
  simp [conjugate]

theorem conjugate_conjugate (g h : G) :
    conjugate N (conjugate N ρ g) h = conjugate N ρ (g * h) := by
  ext n v
  simp [conjugate, map_mul]

variable {ρ} {τ : Representation K N W}

/-- Transport an actual equivalence by normal conjugation. -/
def conjugateEquiv (e : Representation.Equiv ρ τ) (g : G) :
    Representation.Equiv (conjugate N ρ g) (conjugate N τ g) where
  __ := e.toLinearEquiv
  isIntertwining' n := e.isIntertwining' (MulAut.conjNormal g n)

variable (ρ)

/-- The stabilizer of the actual normal representation's equivalence class. -/
def inertia : Subgroup G where
  carrier := {g | Nonempty (Representation.Equiv ρ (conjugate N ρ g))}
  one_mem' := by
    rw [Set.mem_ofPred_eq, conjugate_one]
    exact ⟨Representation.Equiv.refl ρ⟩
  mul_mem' := by
    rintro g h ⟨eg⟩ ⟨eh⟩
    have e := eh.trans (conjugateEquiv N eg h)
    rw [conjugate_conjugate] at e
    exact ⟨e⟩
  inv_mem' := by
    rintro g ⟨eg⟩
    have e := conjugateEquiv N eg.symm g⁻¹
    rw [conjugate_conjugate, mul_inv_cancel, conjugate_one] at e
    exact ⟨e⟩

@[simp] theorem mem_inertia (g : G) :
    g ∈ inertia N ρ ↔ Nonempty (Representation.Equiv ρ (conjugate N ρ g)) := Iff.rfl

theorem inertia_eq_of_equiv (e : Representation.Equiv ρ τ) :
    inertia N ρ = inertia N τ := by
  ext g
  constructor
  · rintro ⟨h⟩
    exact ⟨e.symm.trans (h.trans (conjugateEquiv N e g))⟩
  · rintro ⟨h⟩
    exact ⟨e.trans (h.trans (conjugateEquiv N e.symm g))⟩

end Feit.NormalRepresentationInertia
