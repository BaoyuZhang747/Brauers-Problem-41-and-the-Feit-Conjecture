import Feit.OuterActions

/-!
# The actual fibre product in the virtual determinant argument

Round08 `exc:virtual-determinant`: D consists literally of pairs with equal
images in E. Its normal kernel is identified with ker(piA) times ker(piB),
and its quotient is identified with E using the given surjections.
No representation or character correspondence is assumed in this geometry.
-/

noncomputable section
namespace Feit.VirtualFiberProduct

variable {A B E : Type*} [Group A] [Group B] [Group E]
variable (πA : A →* E) (πB : B →* E)

def subgroup : Subgroup (A × B) :=
  (πA.comp (MonoidHom.fst A B)).eqLocus (πB.comp (MonoidHom.snd A B))

abbrev Ambient := subgroup πA πB

@[simp] theorem mem_subgroup (x : A × B) :
    x ∈ subgroup πA πB ↔ πA x.1 = πB x.2 := Iff.rfl

def fst : Ambient πA πB →* A := (MonoidHom.fst A B).comp (subgroup πA πB).subtype

def snd : Ambient πA πB →* B := (MonoidHom.snd A B).comp (subgroup πA πB).subtype

@[simp] theorem fst_apply (x : Ambient πA πB) : fst πA πB x = x.val.1 := rfl
@[simp] theorem snd_apply (x : Ambient πA πB) : snd πA πB x = x.val.2 := rfl

def projection : Ambient πA πB →* E := πA.comp (fst πA πB)

@[simp] theorem projection_apply (x : Ambient πA πB) : projection πA πB x = πA x.val.1 := rfl

theorem projection_eq_snd (x : Ambient πA πB) : projection πA πB x = πB x.val.2 := x.property

theorem fst_surjective (hB : Function.Surjective πB) : Function.Surjective (fst πA πB) := by
  intro a
  obtain ⟨b, hb⟩ := hB (πA a)
  exact ⟨⟨(a, b), hb.symm⟩, rfl⟩

theorem snd_surjective (hA : Function.Surjective πA) : Function.Surjective (snd πA πB) := by
  intro b
  obtain ⟨a, ha⟩ := hA (πB b)
  exact ⟨⟨(a, b), ha⟩, rfl⟩

theorem projection_surjective (hA : Function.Surjective πA) (hB : Function.Surjective πB) :
    Function.Surjective (projection πA πB) := hA.comp (fst_surjective πA πB hB)

/-- The actual normal subgroup used for the multiplicity representation. -/
abbrev normal : Subgroup (Ambient πA πB) := (projection πA πB).ker

/-- A literal pair of kernel elements is a normal fibre-product element. -/
def normalEquiv : (πA.ker × πB.ker) ≃* normal πA πB where
  toFun x := ⟨⟨(x.1.val, x.2.val), x.1.property.trans x.2.property.symm⟩, x.1.property⟩
  invFun x := (⟨x.val.val.1, x.property⟩, ⟨x.val.val.2, x.val.property.symm.trans x.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem normalEquiv_fst (x : πA.ker × πB.ker) :
    fst πA πB (normalEquiv πA πB x) = x.1.val := rfl

@[simp] theorem normalEquiv_snd (x : πA.ker × πB.ker) :
    snd πA πB (normalEquiv πA πB x) = x.2.val := rfl

@[simp] theorem normalEquiv_symm_fst (x : normal πA πB) :
    ((normalEquiv πA πB).symm x).1.val = fst πA πB x := rfl

@[simp] theorem normalEquiv_symm_snd (x : normal πA πB) :
    ((normalEquiv πA πB).symm x).2.val = snd πA πB x := rfl

/-- The actual inclusion of the product of kernels into the fibre product. -/
def normalInclusion : (πA.ker × πB.ker) →* Ambient πA πB :=
  (normal πA πB).subtype.comp (normalEquiv πA πB).toMonoidHom

theorem normalInclusion_injective : Function.Injective (normalInclusion πA πB) :=
  Subtype.val_injective.comp (normalEquiv πA πB).injective

theorem normalInclusion_range : (normalInclusion πA πB).range = normal πA πB := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (normalEquiv πA πB y).property
  · intro hx
    obtain ⟨y, hy⟩ := (normalEquiv πA πB).surjective ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩

/-- The quotient of D by its normal product is the prescribed E. -/
def quotientEquiv (hA : Function.Surjective πA) (hB : Function.Surjective πB) :
    (Ambient πA πB ⧸ normal πA πB) ≃* E :=
  QuotientGroup.quotientKerEquivOfSurjective (projection πA πB)
    (projection_surjective πA πB hA hB)

@[simp] theorem quotientEquiv_mk (hA : Function.Surjective πA) (hB : Function.Surjective πB)
    (x : Ambient πA πB) :
    quotientEquiv πA πB hA hB (QuotientGroup.mk' (normal πA πB) x) = πA x.val.1 := rfl

end Feit.VirtualFiberProduct
