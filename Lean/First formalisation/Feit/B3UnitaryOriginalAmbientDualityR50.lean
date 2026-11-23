import Feit.B3OddMiddleDualityR44
import Feit.B3UnitaryOddUpperR44

/-! In the original q=3 mod4 GU3 branch the field order is odd, so the
existing odd-middle duality is used at k=1. The literal whole semidirect
group is identified with that middle subgroup, and the existing map is
transported back. Its normal-subgroup, quotient and same-character
properties supply the FromWall odd-duality inputs. No new semidirect
construction or ambient automorphism is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3UnitaryOriginalAmbientDualityR50
open CyclicAutomorphismAmbient

variable {S : Type*} [Group S] (phi : MulAut S)

def wholeEquiv : B3OddMiddleDualityR44.middle phi 1 ≃* Ambient phi where
  toFun := Subtype.val
  invFun x := ⟨x,(B3OddMiddleDualityR44.mem_middle phi 1 x).mpr
    (by simpa only [pow_one] using x.right.property)⟩
  left_inv x := rfl
  right_inv x := rfl
  map_mul' x y := rfl

variable (beta : MulAut S) (hcomm : Commute beta phi)

def ambientDuality : MulAut (Ambient phi) :=
  ((wholeEquiv phi).symm.trans
    (B3OddMiddleDualityR44.automorphism phi 1 beta
      (by simpa only [pow_one] using hcomm))).trans (wholeEquiv phi)

theorem ambientDuality_left (x : Ambient phi) :
    (ambientDuality phi beta hcomm x).left=beta x.left := rfl

theorem ambientDuality_right (x : Ambient phi) :
    (ambientDuality phi beta hcomm x).right=x.right := rfl

theorem normal_map :
    (normal phi).map (ambientDuality phi beta hcomm).toMonoidHom=normal phi := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    refine ⟨(ambientDuality phi beta hcomm).symm x,?_,
      (ambientDuality phi beta hcomm).apply_symm_apply x⟩
    exact hx

theorem quotient_fixed (x : Ambient phi) :
    QuotientGroup.mk' (normal phi) (ambientDuality phi beta hcomm x)=
      QuotientGroup.mk' (normal phi) x := by
  apply (quotientEquiv phi).injective
  rw [quotientEquiv_mk,quotientEquiv_mk,ambientDuality_right]

variable [Finite S] (rho : OrdinaryIrreducibleCharacter S)

theorem duality_on_normal
    (hdual : ∀ s, rho.character (beta s)=star (rho.character s))
    (n : normal phi) :
    (rho.pullbackOfEquiv (normalEquiv phi).symm).character
        (CharacterExtensions.subgroupAut (normal phi) (ambientDuality phi beta hcomm)
          (normal_map phi beta hcomm) n)=
      star ((rho.pullbackOfEquiv (normalEquiv phi).symm).character n) := by
  change rho.character (beta n.val.left)=star (rho.character n.val.left)
  exact hdual n.val.left

theorem original_odd_quotient (hodd : Odd (orderOf phi)) :
    Odd (Nat.card (Ambient phi ⧸ normal phi)) := by
  rw [quotient_card]
  exact hodd

set_option pp.maxSteps 20000 in
#check wholeEquiv
set_option pp.maxSteps 20000 in
#check ambientDuality
set_option pp.maxSteps 20000 in
#check normal_map
set_option pp.maxSteps 20000 in
#check quotient_fixed
set_option pp.maxSteps 20000 in
#check duality_on_normal
set_option pp.maxSteps 20000 in
#check original_odd_quotient
end Feit.B3UnitaryOriginalAmbientDualityR50
