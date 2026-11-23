import Feit.E7DiagonalNormalizedCarrierLineR38

/-! The SAME mixed H=B<h> covers the original ambient group and meets S
properly. The retained normalized-carrier intersection theorem applies
with its trivial line solely to recover the group intersection; the mixed
lower line is constructed separately with the original cocycle. -/
noncomputable section
open scoped IsMulCommutative
open scoped Pointwise
namespace Feit.E7MixedOriginalCarrierGeometryR49
open CyclicNormCarrier

variable {A : Type*} [Group A] [Finite A]

theorem original_intersection (D B : Subgroup A) [D.Normal] (h : A)
    (hBD : B≤D) (hn : h∈Subgroup.normalizer (B : Set A))
    (hp : h^period D h∈B) : carrier B h⊓D=B := by
  exact (E7DiagonalNormalizedCarrierLineR38.exists_line D B h hBD hn hp
    (1 : B→*ℂˣ) 1 (by intros;simp) (by simp)).1

theorem original_cover_and_proper (S D B : Subgroup A) [D.Normal]
    [IsMulCommutative B] (h : A) (hSD : S≤D) (hBD : B≤D)
    (hSB : S⊔B=D) (hgen : D⊔Subgroup.zpowers h=⊤)
    (hn : h∈Subgroup.normalizer (B : Set A)) (hp : h^period D h∈B)
    (hnonabelian : ¬IsMulCommutative S) :
    S⊔carrier B h=⊤ ∧ S⊓carrier B h<S := by
  have hinter := original_intersection D B h hBD hn hp
  have hMB : S⊓carrier B h≤B := by
    intro x hx
    rw [←hinter]
    exact ⟨hx.2,hSD hx.1⟩
  constructor
  · change S⊔(B⊔Subgroup.zpowers h)=⊤
    rw [←sup_assoc,hSB,hgen]
  · apply lt_of_le_of_ne inf_le_left
    intro he
    apply hnonabelian
    apply IsMulCommutative.of_comm
    intro x y
    have hx : x.val∈B := hMB (by rw [he];exact x.property)
    have hy : y.val∈B := hMB (by rw [he];exact y.property)
    exact Subtype.ext (congrArg (fun b : B => b.val)
      (mul_comm (⟨x.val,hx⟩ : B) (⟨y.val,hy⟩ : B)))

theorem original_base_normal (B : Subgroup A) (h : A)
    (hn : h∈Subgroup.normalizer (B : Set A)) :
    (B.subgroupOf (carrier B h)).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer
    (sup_le B.le_normalizer (Subgroup.zpowers_le.mpr hn))

theorem original_monomial_words (B : Subgroup A) (c u d : B) (h : A)
    (hn : h∈Subgroup.normalizer (B : Set A))
    (hbase : ∀ b : B, ∃ r t v : ℕ, b=c^r*u^t*d^v) :
    ∀ x : carrier B h, ∃ r t v k : ℕ, x.val=(c.val^r*u.val^t*d.val^v)*h^k := by
  intro x
  have hx := x.property
  change x.val∈(B⊔Subgroup.zpowers h : Subgroup A) at hx
  rw [←SetLike.mem_coe,
    Subgroup.coe_mul_of_right_le_normalizer_left B (Subgroup.zpowers h)
      (Subgroup.zpowers_le.mpr hn)] at hx
  obtain ⟨b,hb,y,hy,hxy⟩ := hx
  obtain ⟨k,rfl⟩ := (show ∃ k : ℕ, h^k=y from mem_powers_iff_mem_zpowers.mpr hy)
  obtain ⟨r,t,v,hbform⟩ := hbase ⟨b,hb⟩
  have hbval : b=c.val^r*u.val^t*d.val^v := congrArg (fun z : B => z.val) hbform
  exact ⟨r,t,v,k,hxy.symm.trans (congrArg (fun z : A => z*h^k) hbval)⟩

#check original_intersection
#check original_cover_and_proper
#check original_base_normal
#check original_monomial_words
end Feit.E7MixedOriginalCarrierGeometryR49
