import Feit.E7DiagonalPrimeLeviR44
import Feit.LangCarrierGeometryR11
import Mathlib.GroupTheory.IsPerfect

/-! The original same-E6 containment in S=D'. The concrete prime-Levi
range lies in C by construction. For that range the group-only Lang proof
below derives conjugate containment using perfectness of the SAME C^Fq.
Its abstract subgroup argument only avoids reducing matrix expressions
while elaborating the group proof; OriginalLower discharges hLC using the
literal prime-Levi map. No conjugated L<=S conclusion is an input. -/

noncomputable section
namespace Feit.E7DiagonalE6DerivedR44
open E7DiagonalPrimeLeviR44 EndomorphismFixedPeriodR11

section PrimeLevi
variable {F E X : Type} [Field F] [Field E] [Algebra F E] [Group X]
  (C : Subgroup X) (iota : Levi F →* C)
  (basis : Module.Basis (Fin 2) F E) (d : Eˣ)

theorem lower_le_E6 : E7DiagonalPrimeLeviR44.lower (C.subtype.comp iota) basis d ≤ C := by
  rintro _ ⟨x, rfl⟩
  exact (iota (factorsInclusion basis d x)).property
end PrimeLevi

variable {X : Type*} [Group X] (sigma : X →* X) (r : ℕ) (hr : 0 < r)

/-- The original S, embedded into the adjoint-by-field ambient group. -/
def derived : Subgroup (LangCarrierGeometryR11.Ambient sigma r hr) :=
  (commutator (fixed sigma r)).map SemidirectProduct.inl

variable (C LP : Subgroup X) [IsMulCommutative LP]
  (hLC : LP ≤ C) (hLP : ∀ l : LP, sigma l.val = l.val)
  (n : LP) (b : X) (hb : b ∈ C)
  (hLang : b⁻¹ * sigma^[r] b = (n.val)⁻¹)
  [Group.IsPerfect ↥(C ⊓ fixed sigma r : Subgroup X)]

include hLC hb in
theorem conjugate_mem_derived (l : LP) :
    LangCarrierGeometryR11.conjugateFixed sigma r LP hLP n b hLang l ∈
      commutator (fixed sigma r) := by
  let j : (C ⊓ fixed sigma r : Subgroup X) →* fixed sigma r :=
    Subgroup.inclusion inf_le_right
  letI : Group.IsPerfect j.range := Group.IsPerfect.range j
  have hj : j.range ≤ commutator (fixed sigma r) := by
    rw [← Subgroup.commutator_eq_self (H := j.range), commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  apply hj
  refine ⟨⟨b * l.val * b⁻¹, ?_⟩, rfl⟩
  exact ⟨C.mul_mem (C.mul_mem hb (hLC l.property)) (C.inv_mem hb),
    (LangCarrierGeometryR11.conjugateFixed sigma r LP hLP n b hLang l).property⟩

include hLC hb in
theorem conjugate_lower_le_derived :
    LangCarrierGeometryR11.lower sigma r hr LP hLP n b hLang ≤ derived sigma r hr := by
  rintro _ ⟨l, rfl⟩
  exact ⟨LangCarrierGeometryR11.conjugateFixed sigma r LP hLP n b hLang l,
    conjugate_mem_derived sigma r C LP hLC hLP n b hb hLang l, rfl⟩

end Feit.E7DiagonalE6DerivedR44
