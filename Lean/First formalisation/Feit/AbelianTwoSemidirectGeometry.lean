import Feit.ComplementQuotientLines
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Literal group geometry in `abelian_two_detector.tex`, lines 4--9.
The normal subgroup and the middle subgroup are distinct: the latter is the
kernel of the actual projection to P. All complement and quotient conclusions
are derived from the genuine semidirect product N ⋊ (O × P). -/

noncomputable section
namespace Feit.AbelianTwoSemidirectGeometry

open SemidirectProduct
open scoped IsMulCommutative

variable {N O P : Type*} [Group N] [Group O] [Group P]
  (φ : O × P →* MulAut N)

abbrev Ambient := N ⋊[φ] (O × P)

instance [Finite N] [Finite O] [Finite P] : Finite (Ambient φ) :=
  Finite.of_equiv (N × (O × P)) SemidirectProduct.equivProd.symm

def normalN : Subgroup (Ambient φ) := SemidirectProduct.rightHom.ker

instance : (normalN φ).Normal := inferInstanceAs (MonoidHom.ker _).Normal

theorem normalN_eq_range : normalN φ = (SemidirectProduct.inl : N →* Ambient φ).range :=
  SemidirectProduct.range_inl_eq_ker_rightHom.symm

def oddInclusion : O →* Ambient φ :=
  SemidirectProduct.inr.comp (MonoidHom.inl O P)

def twoInclusion : P →* Ambient φ :=
  SemidirectProduct.inr.comp (MonoidHom.inr O P)

def oddComplement : Subgroup (Ambient φ) := (oddInclusion φ).range

def twoComplement : Subgroup (Ambient φ) := (twoInclusion φ).range

def twoProjection : Ambient φ →* P :=
  (MonoidHom.snd O P).comp SemidirectProduct.rightHom

@[simp] theorem twoProjection_apply (x : Ambient φ) :
    twoProjection φ x = x.right.2 := rfl

@[simp] theorem twoProjection_inclusion (p : P) :
    twoProjection φ (twoInclusion φ p) = p := rfl

def middleL : Subgroup (Ambient φ) := (twoProjection φ).ker

instance : (middleL φ).Normal := inferInstanceAs (MonoidHom.ker _).Normal

@[simp] theorem mem_middleL (x : Ambient φ) : x ∈ middleL φ ↔ x.right.2 = 1 := Iff.rfl

theorem normalN_le_middleL : normalN φ ≤ middleL φ := by
  intro x hx
  exact congrArg Prod.snd hx

theorem oddComplement_le_middleL : oddComplement φ ≤ middleL φ := by
  rintro _ ⟨o, rfl⟩
  rfl

theorem middleL_eq_sup : middleL φ = normalN φ ⊔ oddComplement φ := by
  apply le_antisymm
  · intro x hx
    have he : x = SemidirectProduct.inl x.left * oddInclusion φ x.right.1 := by
      apply SemidirectProduct.ext
      · simp [oddInclusion]
      · exact Prod.ext (by simp [oddInclusion]) (by simpa [oddInclusion] using hx)
    rw [he]
    exact Subgroup.mul_mem_sup (by simp [normalN]) ⟨x.right.1, rfl⟩
  · exact sup_le (normalN_le_middleL φ) (oddComplement_le_middleL φ)

theorem middleL_complement : (middleL φ).IsComplement' (twoComplement φ) := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · apply Subgroup.disjoint_def.mpr
    rintro x hx ⟨p, rfl⟩
    have hp : p = 1 := hx
    simp [hp]
  · apply Set.eq_univ_iff_forall.mpr
    intro x
    refine ⟨⟨x.left, (x.right.1, 1)⟩, rfl, twoInclusion φ x.right.2,
      ⟨x.right.2, rfl⟩, ?_⟩
    apply SemidirectProduct.ext <;> simp [twoInclusion]

def quotientEquiv : Ambient φ ⧸ middleL φ ≃* P :=
  QuotientGroup.quotientKerEquivOfRightInverse (twoProjection φ) (twoInclusion φ)
    (twoProjection_inclusion φ)

@[simp] theorem quotientEquiv_mk (x : Ambient φ) :
    quotientEquiv φ (QuotientGroup.mk' (middleL φ) x) = x.right.2 := rfl

def middleProjection : middleL φ →* O :=
  ((MonoidHom.fst O P).comp SemidirectProduct.rightHom).comp (middleL φ).subtype

@[simp] theorem middleProjection_apply (x : middleL φ) :
    middleProjection φ x = (x : Ambient φ).right.1 := rfl

theorem middleProjection_surjective : Function.Surjective (middleProjection φ) := by
  intro o
  exact ⟨⟨oddInclusion φ o, rfl⟩, rfl⟩

theorem middleProjection_ker :
    (middleProjection φ).ker = (normalN φ).subgroupOf (middleL φ) := by
  ext x
  constructor
  · intro hx
    exact Prod.ext hx x.property
  · intro hx
    exact congrArg Prod.fst hx

def middleQuotientEquiv : middleL φ ⧸ (normalN φ).subgroupOf (middleL φ) ≃* O :=
  (QuotientGroup.quotientMulEquivOfEq (middleProjection_ker φ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (middleProjection φ)
      (middleProjection_surjective φ))

instance [IsCyclic O] : IsCyclic (middleL φ ⧸ (normalN φ).subgroupOf (middleL φ)) :=
  isCyclic_of_surjective (middleQuotientEquiv φ).symm.toMonoidHom
    (middleQuotientEquiv φ).symm.surjective

instance [IsMulCommutative P] : IsMulCommutative (Ambient φ ⧸ middleL φ) := by
  apply IsMulCommutative.of_comm
  intro x y
  apply (quotientEquiv φ).injective
  simp [mul_comm]

theorem quotient_card : Nat.card (Ambient φ ⧸ middleL φ) = Nat.card P :=
  Nat.card_congr (quotientEquiv φ).toEquiv

theorem middleQuotient_card :
    Nat.card (middleL φ ⧸ (normalN φ).subgroupOf (middleL φ)) = Nat.card O :=
  Nat.card_congr (middleQuotientEquiv φ).toEquiv

theorem middleQuotient_odd (hO : Odd (Nat.card O)) :
    Odd (Nat.card (middleL φ ⧸ (normalN φ).subgroupOf (middleL φ))) := by
  rwa [middleQuotient_card]

theorem quotient_isPGroup (hP : IsPGroup 2 P) : IsPGroup 2 (Ambient φ ⧸ middleL φ) :=
  hP.of_equiv (quotientEquiv φ).symm

theorem quotient_exponent : Monoid.exponent (Ambient φ ⧸ middleL φ) = Monoid.exponent P :=
  Monoid.exponent_eq_of_mulEquiv (quotientEquiv φ)

theorem quotient_exponent_dvd_card : Monoid.exponent (Ambient φ ⧸ middleL φ) ∣ Nat.card P := by
  rw [quotient_exponent]
  exact Group.exponent_dvd_nat_card

end Feit.AbelianTwoSemidirectGeometry
