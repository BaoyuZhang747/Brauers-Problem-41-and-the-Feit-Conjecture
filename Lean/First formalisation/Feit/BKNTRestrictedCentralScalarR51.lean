import Feit.BKNTOriginalCentralScalarR51
import Feit.BKNTRestrictedGeometryR51

/-! Restrict the original common central scalar to the actual ordinary
inertia ambient. Centralizing its normal subgroup is proved to centralize
the original N, so the original certificate applies without a new premise. -/
noncomputable section
namespace Feit.BKNTRestrictedCentralScalarR51
open BKNT BKNTOrdinaryInertiaR51 BKNTRestrictedGeometryR51 ProjectiveMatrixDuality

variable {G : Type*} [Group G] [Finite G]
  {N H : Subgroup G} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N}
  {φ : OrdinaryIrreducibleCharacter (N.subgroupOf H)}

def originalCentralizer
    (c : Subgroup.centralizer (normal N θ : Set (inertia N θ))) :
    Subgroup.centralizer (N : Set G) :=
  ⟨c.val.val, by
    intro n hn
    have he := c.property (⟨n, normal_le_inertia N θ hn⟩ : inertia N θ) hn
    exact congrArg Subtype.val he⟩

variable (D : GaloisDominance N H θ φ)

def commonScalar (c : Subgroup.centralizer (normal N θ : Set (inertia N θ))) :
    cyclotomicClosureˣ :=
  Classical.choose (BKNTOriginalCentralScalarR51.original_same_central_scalar D (originalCentralizer c))

theorem upper_scalar (c : Subgroup.centralizer (normal N θ : Set (inertia N θ))) :
    D.upper.matrix c.val.val = scalar (commonScalar D c) :=
  (Classical.choose_spec
    (BKNTOriginalCentralScalarR51.original_same_central_scalar D (originalCentralizer c))).1

theorem lower_scalar (c : Subgroup.centralizer (normal N θ : Set (inertia N θ))) :
    D.lower.matrix ⟨c.val.val, centralizer_le_lower φ D c.property⟩ =
      scalar (commonScalar D c) :=
  (Classical.choose_spec
    (BKNTOriginalCentralScalarR51.original_same_central_scalar D (originalCentralizer c))).2

end Feit.BKNTRestrictedCentralScalarR51

run_cmd do
  for n in [``Feit.BKNTRestrictedCentralScalarR51.upper_scalar,
      ``Feit.BKNTRestrictedCentralScalarR51.lower_scalar] do
    match ← Lean.getConstInfo n with
    | .thmInfo _ => Lean.logInfo m!"FEIT_EXPORT {n}"
    | _ => throwError "Not a theorem: {n}"
