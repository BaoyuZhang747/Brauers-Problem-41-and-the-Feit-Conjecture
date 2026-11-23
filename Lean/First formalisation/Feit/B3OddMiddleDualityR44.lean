import Feit.B3FaithfulSemidirectR44
import Feit.B3PairedUpperR44

/-! The literal odd-middle duality map in the B3 paired-upper argument.
An actual automorphism beta of N commuting with the chosen field power
extends by fixing that power. Membership, multiplication, inverse, normal
restriction and quotient fixedness are proved on the original semidirect
coordinates. The original nonsquare construction of beta and its effect on
the same character remain explicit inputs; no middle automorphism is supplied. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3OddMiddleDualityR44
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicSemidirectDetectorGeometry CharacterExtensions

variable {N : Type*} [Group N] (phi : MulAut N) (k : ℕ)

abbrev middle := overgroup (normal phi) (generatorElement phi) k

theorem mem_middle (x : Ambient phi) :
    x ∈ middle phi k ↔ (x.right : MulAut N) ∈ Subgroup.zpowers (phi ^ k) := by
  constructor
  · intro hx
    obtain ⟨n, hn, d, hd, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    change n.right = 1 at hn
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hd
    let pr : Ambient phi →* Subgroup.zpowers phi := SemidirectProduct.rightHom
    have he : (pr d : MulAut N) = (phi ^ k) ^ z := by
      rw [← hz, map_zpow, map_pow]
      rfl
    change (((n * d).right) : MulAut N) ∈ Subgroup.zpowers (phi ^ k)
    rw [SemidirectProduct.mul_right, hn, one_mul]
    change (pr d : MulAut N) ∈ Subgroup.zpowers (phi ^ k)
    rw [he]
    exact Subgroup.zpow_mem_zpowers _ _
  · intro hx
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hx
    let d : Ambient phi := (generatorElement phi ^ k) ^ z
    have hd : d ∈ middle phi k :=
      (show Subgroup.zpowers (generatorElement phi ^ k) ≤ middle phi k from le_sup_right)
        (Subgroup.zpow_mem_zpowers (generatorElement phi ^ k) z)
    have hn : (SemidirectProduct.inl x.left : Ambient phi) ∈ middle phi k :=
      (show normal phi ≤ middle phi k from le_sup_left) (by simp [normal])
    have he : (SemidirectProduct.inl x.left : Ambient phi) * d = x := by
      have hd' : d = SemidirectProduct.inr ((generatorAut phi ^ k) ^ z) := by
        change ((SemidirectProduct.inr (generatorAut phi) : Ambient phi) ^ k) ^ z = _
        rw [← map_pow, ← map_zpow]
      rw [hd']
      apply SemidirectProduct.ext
      · change x.left * 1 = x.left
        exact mul_one x.left
      · apply Subtype.ext
        exact hz
    exact he ▸ (middle phi k).mul_mem hn hd

variable (beta : MulAut N) (hcomm : Commute beta (phi ^ k))

include hcomm in
theorem commutes_right (x : middle phi k) (n : N) :
    beta ((x.val.right : MulAut N) n) = (x.val.right : MulAut N) (beta n) := by
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp ((mem_middle phi k x.val).mp x.property)
  have he := congrArg (fun f : MulAut N => f n) (hcomm.zpow_right z).eq
  simpa only [hz, MulAut.mul_apply] using he

def mapElement (x : middle phi k) : middle phi k :=
  ⟨⟨beta x.val.left, x.val.right⟩,
    (mem_middle phi k _).mpr ((mem_middle phi k x.val).mp x.property)⟩

@[simp] theorem mapElement_left (x : middle phi k) :
    (mapElement phi k beta x).val.left = beta x.val.left := rfl
@[simp] theorem mapElement_right (x : middle phi k) :
    (mapElement phi k beta x).val.right = x.val.right := rfl

def automorphism : MulAut (middle phi k) where
  toFun := mapElement phi k beta
  invFun := mapElement phi k beta.symm
  left_inv x := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · exact beta.symm_apply_apply x.val.left
    · rfl
  right_inv x := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · exact beta.apply_symm_apply x.val.left
    · rfl
  map_mul' x y := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · change beta (x.val.left * (x.val.right : MulAut N) y.val.left) =
        beta x.val.left * (x.val.right : MulAut N) (beta y.val.left)
      rw [map_mul, commutes_right phi k beta hcomm x]
    · rfl

theorem normal_map :
    ((normal phi).subgroupOf (middle phi k)).map
      (automorphism phi k beta hcomm).toMonoidHom =
        (normal phi).subgroupOf (middle phi k) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨(automorphism phi k beta hcomm).symm x, ?_,
      (automorphism phi k beta hcomm).apply_symm_apply x⟩
    exact hx

theorem quotient_fixed (x : middle phi k) :
    QuotientGroup.mk' ((normal phi).subgroupOf (middle phi k))
      (automorphism phi k beta hcomm x) =
    QuotientGroup.mk' ((normal phi).subgroupOf (middle phi k)) x := by
  apply QuotientGroup.eq.mpr
  change (((automorphism phi k beta hcomm x).val)⁻¹ * x.val).right = 1
  change (SemidirectProduct.rightHom : Ambient phi →* _) (_⁻¹ * _) = 1
  rw [map_mul, map_inv]
  exact inv_mul_cancel x.val.right

variable [Finite N] (rho : OrdinaryIrreducibleCharacter N)
local notation "theta" => Irr.ofOrdinary (rho.pullbackOfEquiv (MulEquiv.symm (normalEquiv phi)))

theorem duality_on_normal
    (hdual : ∀ n : N, rho.character (beta n) = star (rho.character n))
    (n : (normal phi).subgroupOf (middle phi k)) :
    normalCharacter (normal phi) theta (middle phi k) le_sup_left
        (subgroupAut ((normal phi).subgroupOf (middle phi k))
          (automorphism phi k beta hcomm) (normal_map phi k beta hcomm) n) =
      star (normalCharacter (normal phi) theta (middle phi k) le_sup_left n) := by
  rw [CharacterExtensions.normalCharacter_apply, CharacterExtensions.normalCharacter_apply]
  change rho.character (beta n.val.val.left) = star (rho.character n.val.val.left)
  exact hdual n.val.val.left

end Feit.B3OddMiddleDualityR44
