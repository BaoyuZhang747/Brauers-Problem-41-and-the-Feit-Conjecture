import Feit.ConductorWidthCode
import Feit.FiniteTensorDecomposition

/-! # The literal parity-code subgroup of a product

These definitions do not assume the unitary input lemma. Each coordinate
has an actual parity homomorphism and the subgroup consists exactly of
tuples whose parity word belongs to the binary code.
-/

noncomputable section
namespace Feit.ConductorWidth.CodeProduct

universe u
variable {n : ℕ} (A : Fin n → Type u) [∀ i, Group (A i)]
  (π : ∀ i, A i →* Multiplicative (ZMod 2))
  (B : Submodule (ZMod 2) (Fin n → ZMod 2))

def codeSubgroup : Subgroup (∀ i, A i) where
  carrier := {g | (fun i => (π i (g i)).toAdd) ∈ B}
  one_mem' := by
    change (fun i => (π i 1).toAdd) ∈ B
    have he : (fun i => (π i 1).toAdd) = 0 := by funext i; simp
    rw [he]
    exact B.zero_mem
  mul_mem' := by
    intro g h hg hh
    change (fun i => (π i (g i * h i)).toAdd) ∈ B
    have he : (fun i => (π i (g i * h i)).toAdd) =
        (fun i => (π i (g i)).toAdd) + (fun i => (π i (h i)).toAdd) := by
      funext i
      simp
    rw [he]
    exact B.add_mem hg hh
  inv_mem' := by
    intro g hg
    simpa using B.neg_mem hg

def label : codeSubgroup A π B →* Multiplicative B where
  toFun g := Multiplicative.ofAdd ⟨fun i => (π i (g.val i)).toAdd, g.property⟩
  map_one' := by apply congrArg Multiplicative.ofAdd; apply Subtype.ext; funext i; simp
  map_mul' g h := by
    apply congrArg Multiplicative.ofAdd
    apply Subtype.ext
    funext i
    simp

@[simp] theorem label_apply (g : codeSubgroup A π B) (i : Fin n) :
    (label A π B g).toAdd.val i = (π i (g.val i)).toAdd := rfl

def normalMap : (∀ i, (π i).ker) →* codeSubgroup A π B where
  toFun g := ⟨fun i => g i, by
    change (fun i => (π i (g i).val).toAdd) ∈ B
    have he : (fun i => (π i (g i).val).toAdd) = 0 := by
      funext i
      have hi := (g i).property
      change π i (g i).val = 1 at hi
      simp [hi]
    rw [he]
    exact B.zero_mem⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem normalMap_injective : Function.Injective (normalMap A π B) := by
  intro g h he
  funext i
  apply Subtype.ext
  exact congrFun (congrArg Subtype.val he) i

@[simp] theorem label_normalMap (g : ∀ i, (π i).ker) :
    label A π B (normalMap A π B g) = 1 := by
  apply congrArg Multiplicative.ofAdd
  apply Subtype.ext
  funext i
  have hi := (g i).property
  change π i (g i).val = 1 at hi
  change (π i (g i).val).toAdd = 0
  simp [hi]

theorem normalMap_range : (normalMap A π B).range = (label A π B).ker := by
  ext g
  constructor
  · rintro ⟨h, rfl⟩
    exact label_normalMap A π B h
  · intro hg
    have he : (label A π B g).toAdd.val = 0 :=
      congrArg (fun b : Multiplicative B => b.toAdd.val) hg
    have hk : ∀ i, g.val i ∈ (π i).ker := by
      intro i
      change π i (g.val i) = 1
      apply Multiplicative.toAdd.injective
      exact congrFun he i
    exact ⟨fun i => ⟨g.val i, hk i⟩, rfl⟩

theorem label_surjective (hπ : ∀ i, Function.Surjective (π i)) :
    Function.Surjective (label A π B) := by
  intro b
  choose g hg using fun i => hπ i (Multiplicative.ofAdd (b.toAdd.val i))
  refine ⟨⟨g, ?_⟩, ?_⟩
  · change (fun i => (π i (g i)).toAdd) ∈ B
    simp only [hg]
    exact b.toAdd.property
  · apply congrArg Multiplicative.ofAdd
    apply Subtype.ext
    funext i
    exact congrArg Multiplicative.toAdd (hg i)

theorem label_zpow_cases (g : codeSubgroup A π B) (j : ℤ) :
    label A π B (g ^ j) = 1 ∨ label A π B (g ^ j) = label A π B g := by
  rw [map_zpow]
  have hj : (j : ZMod 2) = 0 ∨ (j : ZMod 2) = 1 := by
    exact (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) _
  rcases hj with hj | hj
  · left
    apply congrArg Multiplicative.ofAdd
    apply Subtype.ext
    funext i
    change j • ((label A π B g).toAdd.val i) = 0
    rw [zsmul_eq_mul, hj, zero_mul]
  · right
    apply congrArg Multiplicative.ofAdd
    apply Subtype.ext
    funext i
    change j • ((label A π B g).toAdd.val i) = _
    rw [zsmul_eq_mul, hj, one_mul]
    rfl

end Feit.ConductorWidth.CodeProduct
