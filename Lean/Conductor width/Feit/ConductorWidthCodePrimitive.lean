import Feit.ConductorWidthCodeTensor
import Feit.ConductorWidthCodeCentralizer
import Feit.ConductorWidthPrimitiveProduct
import Feit.ConductorWidthPrimitiveExtension
import Feit.ConductorWidthTensorFaithful

/-! Actual primitivity and faithfulness of the code-group character.
The normal tensor is constructed from the actual coordinate restrictions;
no primitivity assumption on the whole normal subgroup is required. -/

noncomputable section
namespace Feit.ConductorWidth.CodeProduct

universe u
variable {n : ℕ} (A : Fin n → Type u) [∀ i, Group (A i)] [∀ i, Finite (A i)]
  (π : ∀ i, A i →* Multiplicative (ZMod 2))
  (B : Submodule (ZMod 2) (Fin n → ZMod 2))
  (η : ∀ i, OrdinaryIrreducibleCharacter (A i))
  (hη : ∀ i, Representation.IsIrreducible ((η i).representation.comp (π i).ker.subtype))

def normalRangeEquiv : (∀ i, (π i).ker) ≃* (normalMap A π B).range :=
  MonoidHom.ofInjective (normalMap_injective A π B)

def normalRangeCharacter : OrdinaryIrreducibleCharacter (normalMap A π B).range :=
  (normalTensor A π η hη).pullbackOfEquiv (normalRangeEquiv A π B).symm

theorem codeOrdinary_extends_normalRangeCharacter (g : (normalMap A π B).range) :
    (codeOrdinary A π B η hη).character g.val =
      (normalRangeCharacter A π B η hη).character g := by
  rw [codeOrdinary_character]
  change (codeRepresentation A π B η).character g.val =
    (normalTensor A π η hη).character ((normalRangeEquiv A π B).symm g)
  calc
    _ = (codeRepresentation A π B η).character
        (normalMap A π B ((normalRangeEquiv A π B).symm g)) := by
      rw [show normalMap A π B ((normalRangeEquiv A π B).symm g) = g.val from
        MonoidHom.apply_ofInjective_symm (normalMap_injective A π B) g]
    _ = _ := congrFun (normal_character A π B η hη) _

theorem codeOrdinary_isPrimitive [∀ i, IsSimpleGroup ((π i).ker)]
    (hne : Pairwise (fun i j => ¬ Nonempty ((π i).ker ≃* (π j).ker)))
    (hp : ∀ i, (OrdinaryIrreducibleCharacter.ofRepresentation
      ((η i).representation.comp (π i).ker.subtype) (hη i)).IsPrimitive) :
    (codeOrdinary A π B η hη).IsPrimitive := by
  let N := (normalMap A π B).range
  letI : N.Normal := by dsimp only [N]; rw [normalMap_range]; infer_instance
  apply primitive_extension N (normalRangeCharacter A π B η hη) _ ?_
    (codeOrdinary_extends_normalRangeCharacter A π B η hη)
  apply (OrdinaryIrreducibleCharacter.isPrimitive_pullbackOfEquiv_iff _ _).mpr
  exact finExternalTensor_isPrimitive n (fun i => (π i).ker) _ hne hp

theorem codeOrdinary_faithful
    (hc : ∀ i, Subgroup.centralizer ((π i).ker : Set (A i)) = ⊥)
    (hcenter : ∀ i, Subgroup.center ((π i).ker) = ⊥)
    (hf : ∀ i, Function.Injective
      (OrdinaryIrreducibleCharacter.ofRepresentation
        ((η i).representation.comp (π i).ker.subtype) (hη i)).representation) :
    Function.Injective (codeOrdinary A π B η hη).representation := by
  let N := (normalMap A π B).range
  letI : N.Normal := by dsimp only [N]; rw [normalMap_range]; infer_instance
  apply faithful_extension_of_trivial_centralizer N
    (normalRangeCharacter A π B η hη) _ ?_
    (codeOrdinary_extends_normalRangeCharacter A π B η hη)
    (normalMap_centralizer_eq_bot A π B hc)
  exact (finExternalTensor_injective_of_centerless n (fun i => (π i).ker) _
    hcenter hf).comp (normalRangeEquiv A π B).symm.injective

end Feit.ConductorWidth.CodeProduct
