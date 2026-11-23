import Feit.CentralCocycleSubgroups

/-! The actual surjective fibre-product map and diagonal quotient map for the common cover. -/

noncomputable section
namespace Feit.CentralCocycleExtension
variable {A Z : Type*} [Group A] [CommGroup Z] (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z) (H : Subgroup A)

theorem normal_le_preimage : normal N α ≤ N.comap (projection N α) := by
  rintro x ⟨n, rfl⟩
  exact n.property

def quotientProjection : Extension N α ⧸ normal N α →* A ⧸ N :=
  QuotientGroup.map (normal N α) N (projection N α) (normal_le_preimage N α)

@[simp] theorem quotientProjection_mk (x : Extension N α) :
    quotientProjection N α (QuotientGroup.mk' (normal N α) x) = QuotientGroup.mk' N x.base := rfl

abbrev Fiber := VirtualDiagonalCentralizer.Ambient (normal N α) (lower N α H)

/-- Projection on the original group coordinates is a genuine map of fibre products. -/
def fiberMap : Fiber N α H →* VirtualDiagonalCentralizer.Ambient N H where
  toFun x := ⟨(x.val.1.base, lowerProjection N α H x.val.2), by
    have he := congrArg (quotientProjection N α) x.property
    exact he⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem fiberMap_fst (x : Fiber N α H) : (fiberMap N α H x).val.1 = x.val.1.base := rfl
@[simp] theorem fiberMap_snd (x : Fiber N α H) :
    (fiberMap N α H x).val.2 = lowerProjection N α H x.val.2 := rfl

theorem fiberMap_surjective : Function.Surjective (fiberMap N α H) := by
  intro d
  have hn : d.val.1 * (d.val.2 : A)⁻¹ ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N (d.val.1 * (d.val.2 : A)⁻¹) = 1
    rw [map_mul, map_inv]
    have he : QuotientGroup.mk' N d.val.1 = QuotientGroup.mk' N (d.val.2 : A) := d.property
    rw [he, mul_inv_cancel]
  let n : N := ⟨d.val.1 * (d.val.2 : A)⁻¹, hn⟩
  let b : lower N α H := ⟨⟨1, d.val.2⟩, d.val.2.property⟩
  let a : Extension N α := normalInclusion N α n * (b : Extension N α)
  have hab : QuotientGroup.mk' (normal N α) a =
      QuotientGroup.mk' (normal N α) (b : Extension N α) := by
    have he : QuotientGroup.mk' (normal N α) (normalInclusion N α n) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨n, rfl⟩
    change QuotientGroup.mk' (normal N α) (normalInclusion N α n * (b : Extension N α)) = _
    rw [map_mul, he, one_mul]
  refine ⟨⟨(a, b), hab⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change (d.val.1 * (d.val.2 : A)⁻¹) * (d.val.2 : A) = d.val.1
    simp [mul_assoc]
  · rfl

variable (hC : Subgroup.centralizer (N : Set A) ≤ H)

/-- The centralizer map is the restriction of the actual cover projection. -/
def centralizerProjection : Subgroup.centralizer (normal N α : Set (Extension N α)) →*
    Subgroup.centralizer (N : Set A) where
  toFun c := ⟨c.val.base, by
    exact (centralizer_normal N α).le c.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem fiberMap_diagonal
    (c : Subgroup.centralizer (normal N α : Set (Extension N α))) :
    fiberMap N α H (VirtualDiagonalCentralizer.diagonalInclusion (normal N α) (lower N α H)
      (centralizer_normal_le_lower N α H hC) c) =
      VirtualDiagonalCentralizer.diagonalInclusion N H hC (centralizerProjection N α c) := rfl

theorem diagonal_le_comap :
    VirtualDiagonalCentralizer.diagonal (normal N α) (lower N α H)
      (centralizer_normal_le_lower N α H hC) ≤
      (VirtualDiagonalCentralizer.diagonal N H hC).comap (fiberMap N α H) := by
  rintro d ⟨c, rfl⟩
  exact ⟨centralizerProjection N α c, (fiberMap_diagonal N α H hC c).symm⟩

/-- This is the genuine quotient map along which the original beta is inflated. -/
def diagonalQuotientMap :
    VirtualDiagonalCentralizer.Quotient (normal N α) (lower N α H)
      (centralizer_normal_le_lower N α H hC) →*
      VirtualDiagonalCentralizer.Quotient N H hC :=
  QuotientGroup.map _ _ (fiberMap N α H) (diagonal_le_comap N α H hC)

@[simp] theorem diagonalQuotientMap_mk (d : Fiber N α H) :
    diagonalQuotientMap N α H hC
      (VirtualDiagonalCentralizer.quotientMap (normal N α) (lower N α H)
        (centralizer_normal_le_lower N α H hC) d) =
      VirtualDiagonalCentralizer.quotientMap N H hC (fiberMap N α H d) := rfl

theorem diagonalQuotientMap_surjective :
    Function.Surjective (diagonalQuotientMap N α H hC) := by
  intro q
  obtain ⟨d, rfl⟩ := VirtualDiagonalCentralizer.quotientMap_surjective N H hC q
  obtain ⟨d', rfl⟩ := fiberMap_surjective N α H d
  exact ⟨VirtualDiagonalCentralizer.quotientMap (normal N α) (lower N α H)
    (centralizer_normal_le_lower N α H hC) d', rfl⟩

end Feit.CentralCocycleExtension
