import Feit.VirtualFiberProduct

/-!
# The diagonal full centralizer in the virtual-character fibre product

For D = A ×_(A/N) H and C = C_A(N) ≤ H, the literal map c ↦ (c,c)
has normal image. This proves the group geometry used in round08
`exc:virtual-centralizer`; no representation or character conclusion is input.
The normality argument uses the fibre equation itself and does not require
the additional ambient supplementation hypothesis A = NH.
-/

noncomputable section
namespace Feit.VirtualDiagonalCentralizer

variable {A : Type*} [Group A] (N H : Subgroup A) [N.Normal]

abbrev centralizer : Subgroup A := Subgroup.centralizer (N : Set A)
abbrev quotientProjection : A →* A ⧸ N := QuotientGroup.mk' N
abbrev subgroupProjection : H →* A ⧸ N := (quotientProjection N).comp H.subtype
abbrev Ambient := VirtualFiberProduct.Ambient (quotientProjection N) (subgroupProjection N H)

variable (hC : centralizer N ≤ H)

/-- The literal diagonal map on the full centralizer. -/
def diagonalInclusion : centralizer N →* Ambient N H where
  toFun c := ⟨((c : A), ⟨c, hC c.property⟩), rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem diagonalInclusion_fst (c : centralizer N) :
    VirtualFiberProduct.fst _ _ (diagonalInclusion N H hC c) = (c : A) := rfl

@[simp] theorem diagonalInclusion_snd (c : centralizer N) :
    (VirtualFiberProduct.snd (quotientProjection N) (subgroupProjection N H)
      (diagonalInclusion N H hC c) : A) = (c : A) := rfl

theorem diagonalInclusion_injective : Function.Injective (diagonalInclusion N H hC) := by
  intro c d he
  exact Subtype.ext (congrArg (VirtualFiberProduct.fst _ _) he)

/-- The actual diagonal subgroup, rather than a new abstract central group. -/
def diagonal : Subgroup (Ambient N H) := (diagonalInclusion N H hC).range

@[simp] theorem mem_diagonal (x : Ambient N H) :
    x ∈ diagonal N H hC ↔
      x.val.1 ∈ centralizer N ∧ x.val.1 = (x.val.2 : A) := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.property, rfl⟩
  · rintro ⟨hc, he⟩
    refine ⟨⟨x.val.1, hc⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext rfl (Subtype.ext he)

/-- A fibre pair conjugates a centralizer element identically in both coordinates. -/
theorem conjugation_eq (x : Ambient N H) (c : centralizer N) :
    x.val.1 * (c : A) * x.val.1⁻¹ =
      (x.val.2 : A) * (c : A) * (x.val.2 : A)⁻¹ := by
  have hn : (x.val.2 : A)⁻¹ * x.val.1 ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N ((x.val.2 : A)⁻¹ * x.val.1) = 1
    rw [map_mul, map_inv]
    have hx : QuotientGroup.mk' N x.val.1 = QuotientGroup.mk' N (x.val.2 : A) := x.property
    rw [hx, inv_mul_cancel]
  have he := congrArg (fun z : A => (x.val.2 : A) * z * x.val.1⁻¹)
    (c.property _ hn)
  simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left,
    mul_inv_cancel_right, inv_mul_cancel_right, mul_inv_cancel, mul_one] using he

theorem conjugation_diagonal (x : Ambient N H) (c : centralizer N) :
    x * diagonalInclusion N H hC c * x⁻¹ =
      diagonalInclusion N H hC (conjugationAction (centralizer N) x.val.1 c) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact (conjugation_eq N H x c).symm

instance diagonal_normal : (diagonal N H hC).Normal where
  conj_mem := by
    intro y hy x
    obtain ⟨c, rfl⟩ := hy
    exact ⟨conjugationAction (centralizer N) x.val.1 c,
      (conjugation_diagonal N H hC x c).symm⟩

/-- The common quotient coordinate of a diagonal centralizer element is cN. -/
@[simp] theorem projection_diagonal (c : centralizer N) :
    VirtualFiberProduct.projection _ _ (diagonalInclusion N H hC c) =
      QuotientGroup.mk' N (c : A) := rfl

def diagonalProjection : centralizer N →* A ⧸ N :=
  (VirtualFiberProduct.projection _ _).comp (diagonalInclusion N H hC)

@[simp] theorem diagonalProjection_apply (c : centralizer N) :
    diagonalProjection N H hC c = QuotientGroup.mk' N (c : A) := rfl

theorem diagonalProjection_ker :
    (diagonalProjection N H hC).ker = N.subgroupOf (centralizer N) := by
  ext c
  exact QuotientGroup.eq_one_iff _

/-- The actual quotient on which the source virtual character is defined. -/
abbrev Quotient := Ambient N H ⧸ diagonal N H hC

def quotientMap : Ambient N H →* Quotient N H hC := QuotientGroup.mk' _

@[simp] theorem quotientMap_diagonal (c : centralizer N) :
    quotientMap N H hC (diagonalInclusion N H hC c) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨c, rfl⟩

theorem quotientMap_surjective : Function.Surjective (quotientMap N H hC) :=
  QuotientGroup.mk'_surjective _

@[simp] theorem quotientMap_ker : (quotientMap N H hC).ker = diagonal N H hC :=
  QuotientGroup.ker_mk' _

/-- Any genuine homomorphism inflated from D/Delta C is trivial on Delta C.
This applies in particular to every representation used in a virtual character. -/
@[simp] theorem inflation_diagonal {P : Type*} [Monoid P]
    (ρ : Quotient N H hC →* P) (c : centralizer N) :
    (ρ.comp (quotientMap N H hC)) (diagonalInclusion N H hC c) = 1 := by
  simp only [MonoidHom.comp_apply, quotientMap_diagonal, map_one]

theorem diagonal_le_inflation_kernel {P : Type*} [Monoid P]
    (ρ : Quotient N H hC →* P) :
    diagonal N H hC ≤ (ρ.comp (quotientMap N H hC)).ker := by
  rintro x ⟨c, rfl⟩
  exact inflation_diagonal N H hC ρ c

end Feit.VirtualDiagonalCentralizer
