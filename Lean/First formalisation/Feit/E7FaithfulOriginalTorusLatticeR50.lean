import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The literal two-dimensional character lattice of the original regular
E7 torus: the diagonal mu2 quotient has characters (a,b) with a+b even.
The integral basis gives x=t^2,y=t*c without a choice of rational square
roots. Only this integer/monomial calculation is proved here; the same
algebraic torus, central product and positive Frobenius dictionary are
precise original source inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7FaithfulOriginalTorusLatticeR50

def characterLattice : AddSubgroup (ℤ × ℤ) where
  carrier := {v | (2 : ℤ) ∣ v.1+v.2}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change (2 : ℤ) ∣ (v.1+w.1)+(v.2+w.2)
    obtain ⟨a,ha⟩ := hv
    obtain ⟨b,hb⟩ := hw
    exact ⟨a+b,by omega⟩
  neg_mem' := by
    intro v hv
    change (2 : ℤ) ∣ -v.1 + -v.2
    obtain ⟨a,ha⟩ := hv
    exact ⟨-a,by omega⟩

theorem original_coordinate_reconstruction (a b : ℤ)
    (h : (2 : ℤ) ∣ a+b) : 2*((a-b)/2)+b=a := by
  obtain ⟨k,hk⟩ := h
  omega

/-- The columns are exactly (2,0) and (1,1). -/
def basisEquiv : (ℤ × ℤ) ≃+ characterLattice where
  toFun v := ⟨(2*v.1+v.2,v.2),⟨v.1+v.2,by ring⟩⟩
  invFun v := ((v.val.1-v.val.2)/2,v.val.2)
  left_inv v := by
    apply Prod.ext
    · change ((2*v.1+v.2-v.2)/2)=v.1
      omega
    · rfl
  right_inv v := by
    apply Subtype.ext
    exact Prod.ext (original_coordinate_reconstruction _ _ v.property) rfl
  map_add' v w := by
    apply Subtype.ext
    apply Prod.ext
    · change 2*(v.1+w.1)+(v.2+w.2)=(2*v.1+v.2)+(2*w.1+w.2)
      ring
    · rfl

def integralBasisEquiv : (ℤ × ℤ) ≃ₗ[ℤ] characterLattice :=
  basisEquiv.toIntLinearEquiv

def coordinates : characterLattice ≃+ (ℤ × ℤ) := basisEquiv.symm

theorem original_basis_vectors :
    (basisEquiv (1,0)).val=(2,0) ∧
      (basisEquiv (0,1)).val=(1,1) := by decide

theorem original_coordinates (v : characterLattice) :
    coordinates v=((v.val.1-v.val.2)/2,v.val.2) := rfl

def quotientCharacter : characterLattice := ⟨(0,2),⟨1,rfl⟩⟩

theorem original_quotient_coordinates :
    coordinates quotientCharacter=(-1,2) := by decide

variable {C : Type*} [CommGroup C]

def monomial (x y : C) (v : characterLattice) : C :=
  x^(coordinates v).1 * y^(coordinates v).2

theorem original_quotient_monomial (x y : C) :
    monomial x y quotientCharacter=y^2/x := by
  simp only [monomial,original_quotient_coordinates, zpow_neg_one,
    zpow_ofNat,div_eq_mul_inv]
  exact mul_comm _ _

def coverCoordinates (t c : C) : C × C := (t^2,t*c)

theorem original_cover_quotient (t c : C) :
    monomial (coverCoordinates t c).1 (coverCoordinates t c).2
      quotientCharacter=c^2 := by
  rw [original_quotient_monomial]
  simp [coverCoordinates,mul_pow,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem original_scalar_coordinates (c : C) : coverCoordinates 1 c=(1,c) := by
  simp [coverCoordinates]

theorem original_scalar_character (c : C) (v : characterLattice) :
    monomial 1 c v=c^v.val.2 := by
  simp only [monomial,one_zpow,one_mul,original_coordinates]

theorem original_quotient_kernel (x y : C) :
    monomial x y quotientCharacter=1 ↔ x=y^2 := by
  rw [original_quotient_monomial,div_eq_one]
  exact eq_comm

theorem original_positive_power_coordinates (t c : C) (p : ℕ) :
    coverCoordinates (t^p) (c^p)=
      ((coverCoordinates t c).1^p,(coverCoordinates t c).2^p) := by
  apply Prod.ext
  · simp only [coverCoordinates]
    rw [← pow_mul,← pow_mul,Nat.mul_comm p 2]
  · simp only [coverCoordinates,mul_pow]

#check basisEquiv
#check integralBasisEquiv
#check original_basis_vectors
#check original_coordinates
#check original_quotient_coordinates
#check original_quotient_monomial
#check original_cover_quotient
#check original_scalar_coordinates
#check original_scalar_character
#check original_quotient_kernel
#check original_positive_power_coordinates
end Feit.E7FaithfulOriginalTorusLatticeR50
