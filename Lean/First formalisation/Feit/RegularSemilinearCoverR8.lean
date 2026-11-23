import Feit.RegularSemilinearExtensionR8
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! The same corrected generators and genuine regular subgroup form a
regular extension cover. The coefficient subgroup comes from the original
G=N*L factorization; no character-stabilizer factorization is assumed. -/
noncomputable section
open scoped Pointwise
namespace Feit.RegularSemilinearCoverR8
open RegularSemilinearExtensionR8
variable {G N Q : Type*} [Group G] [Group N] [Group Q]
  (j : N→*G) (c : G→*MulAut N) (A : Q→*MulAut G) (B : Q→*MulAut N)
  (hj : Function.Injective j) (hc : ∀g n,j (c g n)=g*j n*g⁻¹)
  (hAB : ∀q n,j (B q n)=A q (j n))

include hj hc hAB in
theorem special_normal : (special j A).range.Normal where
  conj_mem := by
    rintro x ⟨n,rfl⟩ g
    exact ⟨action j c A B hj hc hAB g n,special_conjugation j c A B hj hc hAB g n⟩

include hj hc hAB in
theorem centralizer_special : Subgroup.centralizer ((special j A).range:Set (Extension A))=
    (action j c A B hj hc hAB).ker := by
  ext x
  constructor
  · intro hx
    apply MulEquiv.ext
    intro n
    apply special_injective j A hj
    rw [special_conjugation]
    have hh := (Subgroup.mem_centralizer_iff.mp hx) (special j A n) ⟨n,rfl⟩
    calc
      x*special j A n*x⁻¹ = special j A n*x*x⁻¹ := by rw [hh]
      _=special j A n := by group
  · intro hx
    apply Subgroup.mem_centralizer_iff.mpr
    rintro y ⟨n,rfl⟩
    have he := special_conjugation j c A B hj hc hAB x n
    rw [show action j c A B hj hc hAB x=1 from hx] at he
    exact (mul_inv_eq_iff_eq_mul.mp he.symm).symm

def upper (K : Subgroup (Extension A)) : Subgroup (Extension A) := (regular A).range⊔K

def lower (L : Subgroup G) (K : Subgroup (Extension A)) : Subgroup (Extension A) := L.map (regular A)⊔K

theorem regular_cover (L : Subgroup G) (hGL : ∀g:G,∃n:N,∃l:L,g=j n*l.val) :
    (regular A).range=(special j A).range⊔L.map (regular A) := by
  apply le_antisymm
  · rintro x ⟨g,rfl⟩
    obtain ⟨n,l,he⟩ := hGL g
    rw [he,map_mul]
    exact ((special j A).range⊔L.map (regular A)).mul_mem
      (Subgroup.mem_sup_left ⟨n,rfl⟩) (Subgroup.mem_sup_right ⟨l.val,l.property,rfl⟩)
  · refine sup_le ?_ (Subgroup.map_le_range _ _)
    rintro x ⟨n,rfl⟩
    exact ⟨j n,rfl⟩

theorem upper_eq_special_sup (L : Subgroup G) (K : Subgroup (Extension A))
    (hGL : ∀g:G,∃n:N,∃l:L,g=j n*l.val) :
    upper A K=(special j A).range⊔lower A L K := by
  rw [upper,regular_cover j A L hGL,lower,sup_assoc]

include hj hc hAB in
theorem exists_special_lower (L : Subgroup G) (K : Subgroup (Extension A))
    (hGL : ∀g:G,∃n:N,∃l:L,g=j n*l.val) (x : upper A K) :
    ∃n:N,∃b:lower A L K,x.val=special j A n*b.val := by
  letI := special_normal j c A B hj hc hAB
  have hx : x.val∈(special j A).range⊔lower A L K :=
    (upper_eq_special_sup j A L K hGL).le x.property
  rw [←SetLike.mem_coe,
    Subgroup.coe_mul_of_right_le_normalizer_left _ _ (Subgroup.le_normalizer_of_normal)] at hx
  obtain ⟨s,⟨n,rfl⟩,b,hb,he⟩ := hx
  exact ⟨n,⟨b,hb⟩,he.symm⟩

end Feit.RegularSemilinearCoverR8
