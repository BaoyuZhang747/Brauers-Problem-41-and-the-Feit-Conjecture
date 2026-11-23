import Feit.EvenDOriginalActorTensorR44
import Feit.EvenDTrialityCommonFibreR43

/-! The original triality tensor carrier is the exact fibre product for
A = S semidirect B and H = M semidirect B inside A. M is an actual subgroup
of S, and the given lower action is the restriction of the SAME B action.
The constructed equivalence retains every actor element, including a kernel,
and sends the original normal pair (s,m) to the literal normal inclusion.
Its virtual-character consumer transports the original tensor/correction
directly to the fibre used by the finite-cover theorem; no unrelated carrier,
normal constituent or desired pairing is substituted. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalAmbientFibreR44
open VirtualFiberProduct

variable {S B : Type} [Group S] [Group B]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S) = a z m)

abbrev A := S ⋊[a] B
def normal : Subgroup (A a) := (SemidirectProduct.rightHom : A a →* B).ker
instance normal_normal : (normal a).Normal := MonoidHom.normal_ker _

def normalEquiv : S ≃* normal a where
  toFun s := ⟨SemidirectProduct.inl s, rfl⟩
  invFun s := s.val.left
  left_inv _ := rfl
  right_inv s := Subtype.ext (SemidirectProduct.ext rfl s.property.symm)
  map_mul' s t := Subtype.ext (map_mul SemidirectProduct.inl s t)

def quotientEquiv : A a ⧸ normal a ≃* B :=
  QuotientGroup.quotientKerEquivOfSurjective
    (SemidirectProduct.rightHom : A a →* B) SemidirectProduct.rightHom_surjective

@[simp] theorem quotientEquiv_mk (x : A a) :
    quotientEquiv a (QuotientGroup.mk' (normal a) x) = x.right := rfl

/-- The original lower subgroup consists of precisely the pairs (m,z). -/
def lower : Subgroup (A a) where
  carrier := {x | x.left ∈ M}
  one_mem' := M.one_mem
  mul_mem' := by
    intro x y hx hy
    change x.left * a x.right y.left ∈ M
    exact M.mul_mem hx ((hab x.right ⟨y.left, hy⟩) ▸ (b x.right ⟨y.left, hy⟩).property)
  inv_mem' := by
    intro x hx
    change a x.right⁻¹ x.left⁻¹ ∈ M
    exact (hab x.right⁻¹ ⟨x.left⁻¹, M.inv_mem hx⟩) ▸
      (b x.right⁻¹ ⟨x.left⁻¹, M.inv_mem hx⟩).property

local notation "N" => normal a
local notation "H" => lower a M b hab

def lowerEquiv : M ⋊[b] B ≃* H where
  toFun x := ⟨⟨x.left, x.right⟩, x.left.property⟩
  invFun x := ⟨⟨x.val.left, x.property⟩, x.val.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · change (x.left : S) * (b x.right y.left : S) = (x.left : S) * a x.right y.left
      rw [hab]
    · rfl

def lowerNormalEquiv : M ≃* (N).subgroupOf H where
  toFun m := ⟨⟨SemidirectProduct.inl m.val, m.property⟩, rfl⟩
  invFun m := ⟨m.val.val.left, m.val.property⟩
  left_inv _ := rfl
  right_inv m := by
    apply Subtype.ext
    apply Subtype.ext
    exact SemidirectProduct.ext rfl m.property.symm
  map_mul' m n := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_mul SemidirectProduct.inl m.val n.val

abbrev D := EvenDOriginalActorTensorR44.D a b

/-- Equality in the quotient is exactly equality of the original actors. -/
theorem same_actor (x : VirtualDiagonalCentralizer.Ambient N H) :
    x.val.1.right = x.val.2.val.right :=
  congrArg (quotientEquiv a) x.property

/-- The actual tensor carrier maps to the actual ambient-subgroup fibre. -/
def fibreEquiv : D a M b ≃* VirtualDiagonalCentralizer.Ambient N H where
  toFun x := ⟨(⟨x.left.1, x.right⟩, ⟨⟨x.left.2, x.right⟩, x.left.2.property⟩), by
    apply (quotientEquiv a).injective
    rfl⟩
  invFun x := ⟨(x.val.1.left, ⟨x.val.2.val.left, x.val.2.property⟩), x.val.1.right⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact SemidirectProduct.ext rfl (same_actor a M b hab x)
  map_mul' x y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      apply SemidirectProduct.ext
      · change (x.left.2 : S) * (b x.right y.left.2 : S) =
          (x.left.2 : S) * a x.right y.left.2
        rw [hab]
      · rfl

theorem fibreEquiv_normal (s : S) (m : M) :
    fibreEquiv a M b hab (SemidirectProduct.inl (s,m)) =
      VirtualDiagonalCentralizer.normalProductInclusion N H
        (normalEquiv a s, lowerNormalEquiv a M b hab m) := rfl

theorem supplement : N ⊔ H = ⊤ := by
  apply top_unique
  intro x _
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact Subgroup.mul_mem_sup (show SemidirectProduct.inl x.left ∈ N from rfl)
    (show SemidirectProduct.inr x.right ∈ H from M.one_mem)

include hab in
theorem proper (hM : M ≠ ⊤) : N ⊓ H < N := by
  apply lt_of_le_of_ne inf_le_left
  intro he
  apply hM
  apply top_unique
  intro s _
  have hn : SemidirectProduct.inl s ∈ N := rfl
  rw [← he] at hn
  exact hn.2

variable [Finite S] [Finite B]
local instance ambientFinite : Finite (A a) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local instance tensorFinite : Finite (D a M b) :=
  Finite.of_equiv ((S × M) × B) SemidirectProduct.equivProd.symm

def fibreVirtual (v : VirtualCharacter (D a M b)) :
    VirtualCharacter (VirtualDiagonalCentralizer.Ambient N H) :=
  pullbackVirtual (fibreEquiv a M b hab).symm v

/-- The constructed tensor/correction is consumed on the literal original
normal factors, retaining both character arguments and the pairing value. -/
theorem fibreVirtual_pairing (v : VirtualCharacter (D a M b))
    (chi : Irr S) (theta : Irr M) :
    characterInnerProduct
      (fun x : N × (N).subgroupOf H => VirtualCharacter.character
        (fibreVirtual a M b hab v) (VirtualDiagonalCentralizer.normalProductInclusion N H x))
      (fun x => pullbackIrr (normalEquiv a).symm chi x.1 *
        star (pullbackIrr (lowerNormalEquiv a M b hab).symm theta x.2)) =
    characterInnerProduct
      (fun x : S × M => VirtualCharacter.character v (SemidirectProduct.inl x))
      (fun x => chi x.1 * star (theta x.2)) := by
  rw [← pairing_comp_equiv ((normalEquiv a).prodCongr (lowerNormalEquiv a M b hab))]
  congr 1
  · funext x
    rw [fibreVirtual, pullbackVirtual_character]
    change VirtualCharacter.character v ((fibreEquiv a M b hab).symm
      (VirtualDiagonalCentralizer.normalProductInclusion N H
        (normalEquiv a x.1, lowerNormalEquiv a M b hab x.2))) = _
    rw [← fibreEquiv_normal, MulEquiv.symm_apply_apply]
  · funext x
    rw [pullbackIrr_apply, pullbackIrr_apply]
    change chi ((normalEquiv a).symm (normalEquiv a x.1)) *
      star (theta ((lowerNormalEquiv a M b hab).symm
        (lowerNormalEquiv a M b hab x.2))) = _
    rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

theorem fibreVirtual_field (v : VirtualCharacter (D a M b))
    (K : IntermediateField ℚ ℂ) (hv : ∀ x, VirtualCharacter.character v x ∈ K)
    (x : VirtualDiagonalCentralizer.Ambient N H) :
    VirtualCharacter.character (fibreVirtual a M b hab v) x ∈ K := by
  rw [fibreVirtual, pullbackVirtual_character]
  exact hv _

end Feit.EvenDOriginalAmbientFibreR44
