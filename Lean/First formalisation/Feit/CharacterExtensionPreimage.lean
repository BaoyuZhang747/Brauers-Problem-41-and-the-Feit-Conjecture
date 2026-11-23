import Feit.CharacterExtensionRestriction

/-! Literal quotient coordinates for full preimages of quotient subgroups. -/

noncomputable section
namespace Feit.CharacterExtensions

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  (E : Subgroup (A ⧸ N))

/-- The actual full preimage, not an abstract copy of an intermediate group. -/
abbrev quotientPreimage : Subgroup A := E.comap (QuotientGroup.mk' N)

theorem le_quotientPreimage : N ≤ quotientPreimage N E := QuotientGroup.le_comap_mk' N E

def preimageMap : quotientPreimage N E →* E where
  toFun b := ⟨QuotientGroup.mk' N (b : A), b.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' b c := Subtype.ext (map_mul _ _ _)

theorem preimageMap_surjective : Function.Surjective (preimageMap N E) := by
  intro e
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective N (e : A ⧸ N)
  refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
  change QuotientGroup.mk' N a ∈ E
  rw [ha]
  exact e.property

theorem preimageMap_kernel : (preimageMap N E).ker = N.subgroupOf (quotientPreimage N E) := by
  ext b
  change preimageMap N E b = 1 ↔ (b : A) ∈ N
  rw [Subtype.ext_iff]
  exact QuotientGroup.eq_one_iff (b : A)

/-- The canonical isomorphism from the actual intermediate quotient to E. -/
def preimageQuotientEquiv :
    quotientPreimage N E ⧸ N.subgroupOf (quotientPreimage N E) ≃* E :=
  (QuotientGroup.quotientMulEquivOfEq (preimageMap_kernel N E).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (preimageMap N E) (preimageMap_surjective N E))

@[simp] theorem preimageQuotientEquiv_mk (b : quotientPreimage N E) :
    preimageQuotientEquiv N E (QuotientGroup.mk' (N.subgroupOf (quotientPreimage N E)) b) =
      preimageMap N E b := rfl

theorem preimageQuotientEquiv_coe (q : quotientPreimage N E ⧸ N.subgroupOf (quotientPreimage N E)) :
    (preimageQuotientEquiv N E q : A ⧸ N) = quotientInclusion N (quotientPreimage N E) q := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf (quotientPreimage N E)) q
  rfl

theorem lineRestriction_preimage (ℓ : A ⧸ N →* ℂˣ) :
    ℓ.comp (quotientInclusion N (quotientPreimage N E)) =
      (ℓ.comp E.subtype).comp (preimageQuotientEquiv N E).toMonoidHom := by
  apply MonoidHom.ext
  intro q
  exact congrArg ℓ (preimageQuotientEquiv_coe N E q).symm

end Feit.CharacterExtensions
