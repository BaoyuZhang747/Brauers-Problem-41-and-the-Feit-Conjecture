import Feit.BKNTOrdinaryInertiaR51

/-! Exact subgroup geometry after restricting a BKNT comparison to ordinary
inertia. The original normal group and lower character retain explicit
coordinates. Product, centralizer inclusion and proper intersection are
derived from the original comparison and original proper subgroup. -/

noncomputable section
namespace Feit.BKNTRestrictedGeometryR51
open BKNT BKNTOrdinaryInertiaR51

variable {G : Type*} [Group G] [Finite G]
  (N H : Subgroup G) [N.Normal] (θ : OrdinaryIrreducibleCharacter N)

abbrev normal : Subgroup (inertia N θ) := N.subgroupOf (inertia N θ)
def lower : Subgroup (inertia N θ) := H.comap (inertia N θ).subtype

def normalEquiv : N ≃* normal N θ where
  toFun n := ⟨⟨n.val, normal_le_inertia N θ n.property⟩, n.property⟩
  invFun n := ⟨n.val.val, n.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def intersectionEquiv : (normal N θ ⊓ lower N H θ : Subgroup (inertia N θ)) ≃*
    N.subgroupOf H where
  toFun m := ⟨⟨m.val.val, m.property.2⟩, m.property.1⟩
  invFun m := ⟨⟨m.val.val, normal_le_inertia N θ m.property⟩,
    m.property, m.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {N H θ}
  (φ : OrdinaryIrreducibleCharacter (N.subgroupOf H)) (D : GaloisDominance N H θ φ)

include D in
theorem normal_sup_lower : normal N θ ⊔ lower N H θ = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨n, h, hh, he⟩ := original_product H φ D g
  let ni : inertia N θ := ⟨n.val, normal_le_inertia N θ n.property⟩
  have hi_mem : h.val ∈ inertia N θ :=
    (mem_inertia_iff N θ h.val).mpr ((D.stabilizers h 1).mpr hh)
  let hi : inertia N θ := ⟨h.val, hi_mem⟩
  have hni : ni ∈ normal N θ := n.property
  have hhi : hi ∈ lower N H θ := h.property
  have hg : g = ni * hi := Subtype.ext he
  rw [hg]
  exact (normal N θ ⊔ lower N H θ).mul_mem
    ((show normal N θ ≤ normal N θ ⊔ lower N H θ from le_sup_left) hni)
    ((show lower N H θ ≤ normal N θ ⊔ lower N H θ from le_sup_right) hhi)

include D in
theorem centralizer_le_lower :
    Subgroup.centralizer (normal N θ : Set (inertia N θ)) ≤ lower N H θ := by
  intro g hg
  apply D.centralizer_le
  intro n hn
  have he := hg (⟨n, normal_le_inertia N θ hn⟩ : inertia N θ) hn
  exact congrArg Subtype.val he

theorem intersection_lt (hproper : N ⊓ H < N) :
    normal N θ ⊓ lower N H θ < normal N θ := by
  apply lt_of_le_of_ne inf_le_left
  intro he
  have hNH : N ≤ H := by
    intro n hn
    let ni : inertia N θ := ⟨n, normal_le_inertia N θ hn⟩
    have hni : ni ∈ normal N θ := hn
    rw [← he] at hni
    exact hni.2
  exact hproper.ne (inf_eq_left.mpr hNH)

def normalCharacter : OrdinaryIrreducibleCharacter (normal N θ) :=
  θ.pullbackOfEquiv (normalEquiv N θ).symm

def lowerCharacter : OrdinaryIrreducibleCharacter
    (normal N θ ⊓ lower N H θ : Subgroup (inertia N θ)) :=
  φ.pullbackOfEquiv (intersectionEquiv N H θ)

theorem normalCharacter_affords (n : normal N θ) :
    (D.upper.matrix n.val.val : Matrix (Fin D.upper.degree) (Fin D.upper.degree)
      cyclotomicClosure).trace = (normalCharacter (N := N) (θ := θ)).closureCharacter n := by
  rw [D.upper.affords ⟨n.val.val, n.property⟩]
  rfl

theorem lowerCharacter_affords
    (m : (normal N θ ⊓ lower N H θ : Subgroup (inertia N θ))) :
    (D.lower.matrix ⟨m.val.val, m.property.2⟩ :
      Matrix (Fin D.lower.degree) (Fin D.lower.degree) cyclotomicClosure).trace =
        (lowerCharacter φ).closureCharacter m := by
  rw [D.lower.affords ⟨⟨m.val.val, m.property.2⟩, m.property.1⟩]
  rfl

end Feit.BKNTRestrictedGeometryR51

run_cmd do
  for n in [``Feit.BKNTRestrictedGeometryR51.normal_sup_lower,
      ``Feit.BKNTRestrictedGeometryR51.centralizer_le_lower,
      ``Feit.BKNTRestrictedGeometryR51.intersection_lt,
      ``Feit.BKNTRestrictedGeometryR51.normalCharacter_affords,
      ``Feit.BKNTRestrictedGeometryR51.lowerCharacter_affords] do
    match ← Lean.getConstInfo n with
    | .thmInfo _ => Lean.logInfo m!"FEIT_EXPORT {n}"
    | _ => throwError "Not a theorem: {n}"
