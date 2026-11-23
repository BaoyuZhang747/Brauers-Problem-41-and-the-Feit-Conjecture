import Feit.ConductorWidthThielAddChar

/-! Faithful dictionary from the original A-indexed wreath subgroup to the
published subgroup of GL(V). The three operator families have the literal
X, D_epsilon and P_b actions. No scalar sign is added to the generators. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidth.Thiel
open Monomial
variable (m : ℕ) [NeZero m]

abbrev Operators := (Module.End ℂ (Index m → ℂ))ˣ

def ambientOperator : Ambient m →* Operators m :=
  (Monomial.representation (regularAction (Index m)) (coefficient m)).asGroupHom

def matrixX : Operators m := ambientOperator m (X m)
def matrixD (ε : Sign m) : Operators m := ambientOperator m (D m ε)
def matrixP (b : Index m) : Operators m := ambientOperator m (P m b)

theorem matrixX_apply (v : Index m → ℂ) (a : Index m) :
    (matrixX m : Module.End ℂ (Index m → ℂ)) v a =
      (((coefficient m (cyclotomicRoot m) : ℂˣ) : ℂ) ^ (a.val : ZMod m).val) * v a := by
  simp only [matrixX, ambientOperator, Representation.asGroupHom_apply, X,
    Monomial.representation_base, map_pow, Units.val_pow_eq_pow_val]

theorem matrixD_apply (ε : Sign m) (v : Index m → ℂ) (a : Index m) :
    (matrixD m ε : Module.End ℂ (Index m → ℂ)) v a = ((ε a : ℂˣ) : ℂ) * v a := by
  simp only [matrixD, ambientOperator, Representation.asGroupHom_apply, D,
    Monomial.representation_base]
  rfl

theorem matrixP_single (b a : Index m) :
    (matrixP m b : Module.End ℂ (Index m → ℂ)) (Pi.single a 1) = Pi.single (b * a) 1 := by
  exact representation_permutation_single (regularAction (Index m)) (coefficient m) b a

def matrixGenerators : Set (Operators m) :=
  {x | x = matrixX m ∨ (∃ ε : Sign m, x = matrixD m ε) ∨ ∃ b : Index m, x = matrixP m b}

def matrixGroup : Subgroup (Operators m) := Subgroup.closure (matrixGenerators m)

def imageHom : group m →* Operators m := (ambientOperator m).comp (group m).subtype

theorem imageHom_apply (g : group m) :
    (imageHom m g : Module.End ℂ (Index m → ℂ)) = representation m g := rfl

theorem representation_faithful : Function.Injective (representation m) := by
  apply (Monomial.representation_injective (regularAction (Index m)) (coefficient m) ?_
    Subtype.val_injective).comp Subtype.val_injective
  intro b c h
  simpa using congrArg (fun e : Equiv.Perm (Index m) => e 1) h

theorem imageHom_injective : Function.Injective (imageHom m) := by
  intro g h he
  apply representation_faithful m
  exact congrArg Units.val he

theorem image_generators : ambientOperator m '' generators m = matrixGenerators m := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | ⟨ε, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨ε, rfl⟩)
    · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · rintro (rfl | ⟨ε, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨X m, Or.inl rfl, rfl⟩
    · exact ⟨D m ε, Or.inr (Or.inl ⟨ε, rfl⟩), rfl⟩
    · exact ⟨P m b, Or.inr (Or.inr ⟨b, rfl⟩), rfl⟩

theorem imageHom_range : (imageHom m).range = matrixGroup m := by
  rw [imageHom, MonoidHom.range_comp, Subgroup.range_subtype]
  change (Subgroup.closure (generators m)).map (ambientOperator m) = _
  rw [MonoidHom.map_closure, image_generators]
  rfl

def imageEquiv : group m ≃* matrixGroup m :=
  (MonoidHom.ofInjective (imageHom_injective m)).trans (MulEquiv.subgroupCongr (imageHom_range m))

theorem imageEquiv_apply (g : group m) : (imageEquiv m g).val = imageHom m g := rfl

instance matrixGroupFinite : Finite (matrixGroup m) :=
  Finite.of_surjective (imageEquiv m) (imageEquiv m).surjective

theorem ordinary_character_image (g : group m) :
    (ordinary m).character g = LinearMap.trace ℂ (Index m → ℂ)
      ((imageEquiv m g).val : Module.End ℂ (Index m → ℂ)) := by
  rw [ordinary_character, imageEquiv_apply, imageHom_apply]
  rfl

end Feit.ConductorWidth.Thiel
