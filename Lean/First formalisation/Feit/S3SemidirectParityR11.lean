import Feit.S3ParityR11
import Mathlib.GroupTheory.SemidirectProduct

/-! Actual subgroup and quotient coordinates for the rational S3 extension.
The middle group is the parity kernel, and every element outside it lies
over an actual subgroup of Gamma of order two. -/
noncomputable section
namespace Feit.S3SemidirectParityR11
open SemidirectProduct

variable {N : Type*} [Group N]
  (Gamma : Subgroup (Equiv.Perm (Fin 3))) (phi : Gamma →* MulAut N)

abbrev Ambient := N ⋊[phi] Gamma

instance [Finite N] : Finite (Ambient Gamma phi) :=
  Finite.of_equiv (N × Gamma) SemidirectProduct.equivProd.symm

def normalN : Subgroup (Ambient Gamma phi) := SemidirectProduct.rightHom.ker

instance : (normalN Gamma phi).Normal := inferInstanceAs (MonoidHom.ker _).Normal

def normalEquiv : N ≃* normalN Gamma phi where
  toFun n := ⟨SemidirectProduct.inl n, rfl⟩
  invFun x := x.val.left
  left_inv _ := rfl
  right_inv x := Subtype.ext (SemidirectProduct.ext rfl x.property.symm)
  map_mul' n m := Subtype.ext (map_mul SemidirectProduct.inl n m)

@[simp] theorem normalEquiv_val (n : N) :
    (normalEquiv Gamma phi n).val = SemidirectProduct.inl n := rfl

@[simp] theorem normalEquiv_symm_apply (x : normalN Gamma phi) :
    (normalEquiv Gamma phi).symm x = x.val.left := rfl

def preimage (H : Subgroup Gamma) : Subgroup (Ambient Gamma phi) :=
  H.comap SemidirectProduct.rightHom

theorem normalN_le_preimage (H : Subgroup Gamma) : normalN Gamma phi ≤ preimage Gamma phi H := by
  intro x hx
  change x.right ∈ H
  change x.right = 1 at hx
  rw [hx]
  exact H.one_mem

def restrictedAction (H : Subgroup Gamma) : H →* MulAut N := phi.comp H.subtype

def preimageEquiv (H : Subgroup Gamma) :
    N ⋊[restrictedAction Gamma phi H] H ≃* preimage Gamma phi H where
  toFun x := ⟨⟨x.left, x.right.val⟩, x.right.property⟩
  invFun x := ⟨x.val.left, ⟨x.val.right, x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem preimageEquiv_inl (H : Subgroup Gamma) (n : N) :
    (preimageEquiv Gamma phi H (SemidirectProduct.inl n)).val =
      SemidirectProduct.inl n := rfl

def preimageProjection (H : Subgroup Gamma) : preimage Gamma phi H →* H :=
  (SemidirectProduct.rightHom.comp (preimage Gamma phi H).subtype).codRestrict H
    (fun x => x.property)

theorem preimageProjection_surjective (H : Subgroup Gamma) :
    Function.Surjective (preimageProjection Gamma phi H) := by
  intro h
  exact ⟨⟨SemidirectProduct.inr h.val, h.property⟩, rfl⟩

theorem preimageProjection_ker (H : Subgroup Gamma) :
    (preimageProjection Gamma phi H).ker =
      (normalN Gamma phi).subgroupOf (preimage Gamma phi H) := by
  ext x
  change (⟨x.val.right, x.property⟩ : H) = 1 ↔ x.val.right = 1
  exact Subtype.ext_iff

def preimageQuotientEquiv (H : Subgroup Gamma) :
    preimage Gamma phi H ⧸ (normalN Gamma phi).subgroupOf (preimage Gamma phi H) ≃* H :=
  (QuotientGroup.quotientMulEquivOfEq (preimageProjection_ker Gamma phi H).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (preimageProjection Gamma phi H)
      (preimageProjection_surjective Gamma phi H))

def middle : Subgroup (Ambient Gamma phi) := preimage Gamma phi (S3ParityR11.evenSubgroup Gamma)

instance : (middle Gamma phi).Normal :=
  inferInstanceAs ((S3ParityR11.evenSubgroup Gamma).comap SemidirectProduct.rightHom).Normal

theorem normalN_le_middle : normalN Gamma phi ≤ middle Gamma phi :=
  normalN_le_preimage Gamma phi _

theorem middleQuotient_cyclic :
    IsCyclic (middle Gamma phi ⧸ (normalN Gamma phi).subgroupOf (middle Gamma phi)) :=
  isCyclic_of_surjective (preimageQuotientEquiv Gamma phi (S3ParityR11.evenSubgroup Gamma)).symm.toMonoidHom
    (preimageQuotientEquiv Gamma phi (S3ParityR11.evenSubgroup Gamma)).symm.surjective

theorem middleQuotient_odd :
    Odd (Nat.card (middle Gamma phi ⧸ (normalN Gamma phi).subgroupOf (middle Gamma phi))) := by
  change Odd (Nat.card (preimage Gamma phi (S3ParityR11.evenSubgroup Gamma) ⧸
    (normalN Gamma phi).subgroupOf (preimage Gamma phi (S3ParityR11.evenSubgroup Gamma))))
  rw [Nat.card_congr (preimageQuotientEquiv Gamma phi (S3ParityR11.evenSubgroup Gamma)).toEquiv]
  exact S3ParityR11.even_card_odd Gamma

def parityProjection : Ambient Gamma phi →* ℤˣ :=
  (S3ParityR11.parity Gamma).comp SemidirectProduct.rightHom

theorem parityProjection_ker : (parityProjection Gamma phi).ker = middle Gamma phi := by
  ext x
  rfl

def upperQuotientEquiv : Ambient Gamma phi ⧸ middle Gamma phi ≃* (parityProjection Gamma phi).range :=
  (QuotientGroup.quotientMulEquivOfEq (parityProjection_ker Gamma phi).symm).trans
    (QuotientGroup.quotientKerEquivRange (parityProjection Gamma phi))

theorem upperQuotient_card_dvd_two : Nat.card (Ambient Gamma phi ⧸ middle Gamma phi) ∣ 2 := by
  rw [Nat.card_congr (upperQuotientEquiv Gamma phi).toEquiv]
  have h := Subgroup.card_subgroup_dvd_card (parityProjection Gamma phi).range
  simpa [Nat.card_eq_fintype_card] using h

theorem upperQuotient_cyclic : IsCyclic (Ambient Gamma phi ⧸ middle Gamma phi) :=
  isCyclic_of_card_dvd_prime (upperQuotient_card_dvd_two Gamma phi)

theorem outside_local (a : Ambient Gamma phi) (ha : a ∉ middle Gamma phi) :
    ∃ H : Subgroup Gamma, Nat.card H = 2 ∧ a ∈ preimage Gamma phi H ∧
      ∀ q : preimage Gamma phi H ⧸ (normalN Gamma phi).subgroupOf (preimage Gamma phi H),
        q ^ 2 = 1 := by
  have hpar : S3ParityR11.parity Gamma a.right ≠ 1 := ha
  let H := Subgroup.zpowers a.right
  have hcard : Nat.card H = 2 := S3ParityR11.odd_zpowers_card Gamma a.right hpar
  refine ⟨H, hcard, Subgroup.mem_zpowers _, ?_⟩
  intro q
  apply (preimageQuotientEquiv Gamma phi H).injective
  rw [map_pow, map_one, ← hcard]
  exact pow_card_eq_one'

end Feit.S3SemidirectParityR11
