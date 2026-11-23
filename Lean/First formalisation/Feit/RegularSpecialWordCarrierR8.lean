import Feit.RegularSemilinearExtensionR8

/-! Literal special-left words in a regular semidirect extension. The
preferred action square, rather than an assertion about the final defect,
proves that a right-trivial product has its entire left matrix in N. -/
noncomputable section
namespace Feit.RegularSpecialWordCarrierR8
open RegularSemilinearExtensionR8
variable {N G Q : Type*} [Group N] [Group G] [Group Q]
  (j : N→*G) (A : Q→*MulAut G) (B : Q→*MulAut N)
  (hAB : ∀q n,j (B q n)=A q (j n))

def carrier : Subgroup (Extension A) where
  carrier := {x | x.left∈j.range}
  one_mem' := ⟨1,map_one j⟩
  mul_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨n*B x.right m,?_⟩
    change j (n*B x.right m)=x.left*A x.right y.left
    rw [map_mul,hAB,hn,hm]
  inv_mem' := by
    rintro x ⟨n,hn⟩
    refine ⟨B x.right⁻¹ n⁻¹,?_⟩
    change j (B x.right⁻¹ n⁻¹)=A x.right⁻¹ x.left⁻¹
    rw [hAB,j.map_inv,hn]

theorem regular_mem (g : G) : regular A g∈carrier j A B hAB ↔g∈j.range := Iff.rfl

theorem word_mem (n : N) (q : Q) : (⟨j n,q⟩ : Extension A)∈carrier j A B hAB := ⟨n,rfl⟩

theorem right_kernel : carrier j A B hAB⊓(SemidirectProduct.rightHom : Extension A→*Q).ker=(special j A).range := by
  ext x
  constructor
  · rintro ⟨⟨n,hn⟩,hx⟩
    refine ⟨n,?_⟩
    apply SemidirectProduct.ext
    · exact hn
    · exact hx.symm
  · rintro ⟨n,rfl⟩
    exact ⟨⟨n,rfl⟩,rfl⟩

theorem generated (a t : Extension A) (ha : a∈carrier j A B hAB) (ht : t∈carrier j A B hAB) :
    Subgroup.closure ({a,t}:Set (Extension A))≤carrier j A B hAB := by
  apply (Subgroup.closure_le _).mpr
  intro x hx
  rcases (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hx : x=a ∨ x=t) with rfl|rfl
  · exact ha
  · exact ht

theorem special_defect (L : Subgroup G) (U : Subgroup (Extension A))
    (hUL : U⊓(regular A).range=L.map (regular A))
    (x : Extension A) (hxU : x∈U) (hxN : x∈carrier j A B hAB)
    (hxright : SemidirectProduct.rightHom x=1) :
    x∈(L.comap j).map (special j A) := by
  obtain ⟨n,hn⟩ := (right_kernel j A B hAB).le ⟨hxN,hxright⟩
  refine ⟨n,?_,hn⟩
  have hxG : x∈(regular A).range := ⟨j n,hn⟩
  obtain ⟨g,hg,he⟩ := hUL.le ⟨hxU,hxG⟩
  have hnj : j n=g := regular_injective A (hn.trans he.symm)
  change j n∈(L : Set G)
  rw [hnj]
  exact hg

end Feit.RegularSpecialWordCarrierR8
