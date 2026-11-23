import Feit.AbelianTwoSemidirectGeometry

/-! Coordinates and literal involution overgroups for the same ambient group
in `abelian_two_detector.tex`. The same normal subgroup is retained in the
middle quotient and in every involution restriction group. -/

noncomputable section
namespace Feit.AbelianTwoSemidirectGeometry

open SemidirectProduct
open scoped IsMulCommutative

variable {N O P : Type*} [Group N] [Group O] [Group P]
  (φ : O × P →* MulAut N)

def normalEquiv : N ≃* normalN φ where
  toFun n := ⟨SemidirectProduct.inl n, rfl⟩
  invFun x := (x : Ambient φ).left
  left_inv _ := rfl
  right_inv x := Subtype.ext (SemidirectProduct.ext rfl x.property.symm)
  map_mul' n m := Subtype.ext (map_mul SemidirectProduct.inl n m)

theorem twoInclusion_injective : Function.Injective (twoInclusion φ) :=
  (show Function.LeftInverse (twoProjection φ) (twoInclusion φ) from
    twoProjection_inclusion φ).injective

def twoComplementEquiv : P ≃* twoComplement φ :=
  MonoidHom.ofInjective (twoInclusion_injective φ)

theorem oddInclusion_injective : Function.Injective (oddInclusion φ) := by
  intro o o' h
  exact congrArg (fun x : Ambient φ => x.right.1) h

def oddComplementEquiv : O ≃* oddComplement φ :=
  MonoidHom.ofInjective (oddInclusion_injective φ)

def oddAction : O →* MulAut N := φ.comp (MonoidHom.inl O P)

def middleEquiv : N ⋊[oddAction φ] O ≃* middleL φ where
  toFun x := ⟨⟨x.left, (x.right, 1)⟩, rfl⟩
  invFun x := ⟨(x : Ambient φ).left, (x : Ambient φ).right.1⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (SemidirectProduct.ext rfl (Prod.ext rfl x.property.symm))
  map_mul' x y := by
    apply Subtype.ext
    apply SemidirectProduct.ext <;> simp [oddAction] <;> rfl

@[simp] theorem middleEquiv_inl (n : N) :
    ((middleEquiv φ (SemidirectProduct.inl n) : middleL φ) : Ambient φ) =
      SemidirectProduct.inl n := rfl

@[simp] theorem middleEquiv_inr (o : O) :
    ((middleEquiv φ (SemidirectProduct.inr o) : middleL φ) : Ambient φ) =
      oddInclusion φ o := rfl

theorem two_quotient_surjective :
    Function.Surjective ((QuotientGroup.mk' (middleL φ)).comp (twoInclusion φ)) := by
  intro q
  refine ⟨quotientEquiv φ q, ?_⟩
  apply (quotientEquiv φ).injective
  rfl

theorem twoComplement_card : Nat.card (twoComplement φ) = Nat.card P :=
  (Nat.card_congr (twoComplementEquiv φ).toEquiv).symm

theorem oddComplement_card : Nat.card (oddComplement φ) = Nat.card O :=
  (Nat.card_congr (oddComplementEquiv φ).toEquiv).symm

theorem twoComplement_isPGroup (hP : IsPGroup 2 P) : IsPGroup 2 (twoComplement φ) :=
  hP.of_equiv (twoComplementEquiv φ)

instance [IsMulCommutative P] : IsMulCommutative (twoComplement φ) :=
  inferInstanceAs (IsMulCommutative (twoInclusion φ).range)

instance [IsCyclic O] : IsCyclic (oddComplement φ) :=
  isCyclic_of_surjective (oddComplementEquiv φ).toMonoidHom
    (oddComplementEquiv φ).surjective

theorem quotient_card_two_pow [Finite P] (hP : IsPGroup 2 P) :
    ∃ a : ℕ, Nat.card (Ambient φ ⧸ middleL φ) = 2 ^ a := by
  rw [quotient_card]
  exact IsPGroup.iff_card.mp hP

theorem odd_component_of_involution [Finite O] (hO : Odd (Nat.card O))
    (t : O × P) (ht : orderOf t = 2) : t.1 = 1 := by
  have hd : orderOf t.1 ∣ 2 := ht ▸ orderOf_map_dvd (MonoidHom.fst O P) t
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · exact orderOf_eq_one_iff.mp h
  · have ho := hO.of_dvd_nat (orderOf_dvd_natCard t.1)
    rw [h] at ho
    exact False.elim ((Nat.not_even_iff_odd.mpr ho) ⟨1, rfl⟩)

theorem involution_in_twoComplement [Finite O] (hO : Odd (Nat.card O))
    (t : O × P) (ht : orderOf t = 2) :
    (SemidirectProduct.inr t : Ambient φ) ∈ twoComplement φ := by
  refine ⟨t.2, ?_⟩
  apply SemidirectProduct.inr_injective.eq_iff.mpr
  exact Prod.ext (odd_component_of_involution hO t ht).symm rfl

def involutionGroup (t : O × P) : Subgroup (Ambient φ) :=
  (Subgroup.zpowers t).comap SemidirectProduct.rightHom

theorem normalN_le_involutionGroup (t : O × P) : normalN φ ≤ involutionGroup φ t := by
  intro x hx
  change x.right ∈ Subgroup.zpowers t
  change x.right = 1 at hx
  rw [hx]
  exact Subgroup.one_mem _

def involutionProjection (t : O × P) : involutionGroup φ t →* Subgroup.zpowers t where
  toFun x := ⟨(x : Ambient φ).right, x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem involutionProjection_surjective (t : O × P) :
    Function.Surjective (involutionProjection φ t) := by
  intro q
  exact ⟨⟨SemidirectProduct.inr (q : O × P), q.property⟩, rfl⟩

theorem involutionProjection_ker (t : O × P) :
    (involutionProjection φ t).ker = (normalN φ).subgroupOf (involutionGroup φ t) := by
  ext x
  exact Subtype.ext_iff

def involutionQuotientEquiv (t : O × P) :
    involutionGroup φ t ⧸ (normalN φ).subgroupOf (involutionGroup φ t) ≃*
      Subgroup.zpowers t :=
  (QuotientGroup.quotientMulEquivOfEq (involutionProjection_ker φ t).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (involutionProjection φ t)
      (involutionProjection_surjective φ t))

instance (t : O × P) :
    IsCyclic (involutionGroup φ t ⧸ (normalN φ).subgroupOf (involutionGroup φ t)) :=
  isCyclic_of_surjective (involutionQuotientEquiv φ t).symm.toMonoidHom
    (involutionQuotientEquiv φ t).symm.surjective

theorem involutionQuotient_card (t : O × P) (ht : orderOf t = 2) :
    Nat.card (involutionGroup φ t ⧸ (normalN φ).subgroupOf (involutionGroup φ t)) = 2 := by
  rw [Nat.card_congr (involutionQuotientEquiv φ t).toEquiv, Nat.card_zpowers, ht]

theorem involutionGroup_eq_sup (t : O × P) :
    involutionGroup φ t = normalN φ ⊔ Subgroup.zpowers (SemidirectProduct.inr t) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := hx
    rw [← SemidirectProduct.inl_left_mul_inr_right x]
    apply Subgroup.mul_mem_sup
    · rfl
    · change t ^ i = x.right at hi
      rw [← hi, map_zpow]
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) i
  · apply sup_le (normalN_le_involutionGroup φ t)
    apply Subgroup.zpowers_le_of_mem
    exact Subgroup.mem_zpowers t

end Feit.AbelianTwoSemidirectGeometry
