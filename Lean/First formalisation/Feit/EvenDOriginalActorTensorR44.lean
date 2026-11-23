import Feit.EvenDTrialityTensorR43
import Feit.F4EqualTorusStabilizerR35

/-! Use the projected characters on S semidirect B and M semidirect B
on the manuscript's original (S x M) semidirect B. The equality of actor
coordinates defines the actual fibre isomorphism. Both ordinary normal
characters are kept on their original S and M, without replacing B by
an automorphism image or replacing beta by an unnamed contragredient. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.EvenDOriginalActorTensorR44
open VirtualFiberProduct

variable {S M B : Type} [Group S] [Group M] [Group B]
  (a : B →* MulAut S) (b : B →* MulAut M)

/-- Here M is the whole Levi group, so no commutativity is imposed. -/
def productAction : B →* MulAut (S × M) where
  toFun x := (a x).prodCongr (b x)
  map_one' := by ext y <;> simp [MulEquiv.prodCongr]
  map_mul' x y := by ext z <;> simp [MulEquiv.prodCongr]

abbrev D := (S × M) ⋊[productAction a b] B
local notation "pS" => (SemidirectProduct.rightHom : S ⋊[a] B →* B)
local notation "pM" => (SemidirectProduct.rightHom : M ⋊[b] B →* B)

/-- The literal common-actor fibre, with the original B unchanged. -/
def fibreEquiv : D a b ≃* Ambient pS pM where
  toFun x := ⟨(⟨x.left.1, x.right⟩, ⟨x.left.2, x.right⟩), rfl⟩
  invFun x := ⟨(x.val.1.left, x.val.2.left), x.val.1.right⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply SemidirectProduct.ext
      · rfl
      · exact x.property
  map_mul' _ _ := rfl

theorem fibreEquiv_normal (s : S) (m : M) :
    (fibreEquiv a b (SemidirectProduct.inl (s,m))).val =
      (SemidirectProduct.inl s, SemidirectProduct.inl m) := rfl

variable [Finite S] [Finite M] [Finite B]
local instance upperFinite : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local instance lowerFinite : Finite (M ⋊[b] B) :=
  Finite.of_equiv (M × B) SemidirectProduct.equivProd.symm

/-- Reuse the actual integral R43 tensor, transported to the original group. -/
def tensor (v : VirtualCharacter (S ⋊[a] B)) (w : VirtualCharacter (M ⋊[b] B)) :
    VirtualCharacter (D a b) :=
  pullbackVirtual (fibreEquiv a b) (EvenDTrialityTensorR43.tensor pS pM v w)

theorem tensor_values (v : VirtualCharacter (S ⋊[a] B))
    (w : VirtualCharacter (M ⋊[b] B)) (x : D a b) :
    VirtualCharacter.character (tensor a b v w) x =
      VirtualCharacter.character v ⟨x.left.1, x.right⟩ *
        VirtualCharacter.character w (⟨x.left.2, x.right⟩ : M ⋊[b] B)⁻¹ := by
  rw [tensor, pullbackVirtual_character, EvenDTrialityTensorR43.tensor_values]
  rfl

theorem tensor_field (v : VirtualCharacter (S ⋊[a] B))
    (w : VirtualCharacter (M ⋊[b] B)) (K : IntermediateField ℚ ℂ)
    (hv : ∀ x, VirtualCharacter.character v x ∈ K)
    (hw : ∀ x, VirtualCharacter.character w x ∈ K) (x : D a b) :
    VirtualCharacter.character (tensor a b v w) x ∈ K := by
  rw [tensor_values]
  exact K.mul_mem (hv _) (hw _)

/-- The original chi and beta pair with the two original normal restrictions. -/
theorem normal_pairing (v : VirtualCharacter (S ⋊[a] B))
    (w : VirtualCharacter (M ⋊[b] B)) (chi : Irr S) (beta : Irr M) :
    characterInnerProduct (fun x : S × M => chi x.1 * star (beta x.2))
      (fun x => VirtualCharacter.character (tensor a b v w) (SemidirectProduct.inl x)) =
      characterInnerProduct (chi : S → ℂ)
        (fun n => VirtualCharacter.character v (SemidirectProduct.inl n)) *
      characterInnerProduct (beta : M → ℂ)
        (fun m => VirtualCharacter.character w (SemidirectProduct.inl m)) := by
  have hL : characterInnerProduct (fun m : M => beta m⁻¹)
      (fun m => VirtualCharacter.character w (SemidirectProduct.inl m⁻¹)) =
      characterInnerProduct (beta : M → ℂ)
        (fun m => VirtualCharacter.character w (SemidirectProduct.inl m)) := by
    letI : Fintype M := Fintype.ofFinite _
    rw [characterInnerProduct_comm (beta : M → ℂ)
      (fun m => VirtualCharacter.character w (SemidirectProduct.inl m))]
    unfold characterInnerProduct
    simp only [inv_inv]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    exact mul_comm _ _
  simp only [tensor_values, ← irr_inv]
  change characterInnerProduct (fun x : S × M => chi x.1 * beta x.2⁻¹)
    (fun x => VirtualCharacter.character v (SemidirectProduct.inl x.1) *
      VirtualCharacter.character w (SemidirectProduct.inl x.2)⁻¹) = _
  simp only [← map_inv]
  have h := characterInnerProduct_externalProduct
    (fun n : S => chi n)
    (fun n : S => VirtualCharacter.character v (SemidirectProduct.inl n))
    (fun m : M => beta m⁻¹)
    (fun m : M => VirtualCharacter.character w (SemidirectProduct.inl m⁻¹))
  exact h.trans (congrArg
    (fun z => characterInnerProduct (chi : S → ℂ)
      (fun n => VirtualCharacter.character v (SemidirectProduct.inl n)) * z) hL)

/-- Actual DL restrictions give the normal coefficient before the one sign
correction: epsilon times m squared, on the same original normal product. -/
theorem coefficient_from_restrictions
    (v : VirtualCharacter (S ⋊[a] B)) (w : VirtualCharacter (M ⋊[b] B))
    (RU : VirtualCharacter S) (RL : VirtualCharacter M)
    (hU : ∀ n, VirtualCharacter.character v (SemidirectProduct.inl n) =
      VirtualCharacter.character RU n)
    (hL : ∀ m, VirtualCharacter.character w (SemidirectProduct.inl m) =
      VirtualCharacter.character RL m)
    (chi : Irr S) (beta : Irr M) (epsilon m : ℤ)
    (hupper : RU chi = epsilon * m) (hlower : RL beta = m) :
    characterInnerProduct (fun x : S × M => chi x.1 * star (beta x.2))
      (fun x => VirtualCharacter.character (tensor a b v w) (SemidirectProduct.inl x)) =
      ((epsilon * (m*m) : ℤ) : ℂ) := by
  rw [normal_pairing]
  simp only [hU, hL, VirtualCharacter.coefficient_eq_pairing, hupper, hlower,
    Int.cast_mul]
  ring

end Feit.EvenDOriginalActorTensorR44
