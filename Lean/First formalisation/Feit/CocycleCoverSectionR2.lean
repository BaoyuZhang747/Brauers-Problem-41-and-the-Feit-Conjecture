import Feit.CentralCocycleSubgroups
import Feit.InvariantProjectiveOperators
import Feit.ProjectiveCochains

/-!
# Pulling an actual cover line back to a quotient cochain

The section is the literal scalar-one lift. Its descent modulo the embedded
normal subgroup and its multiplication defect are proved in the actual
central extension. This is used with the constructed virtual determinant.
-/

noncomputable section
namespace Feit.CentralCocycleExtension

variable {A Z : Type*} [Group A] [CommGroup Z]
  (N : Subgroup A) [N.Normal] (α : NormalizedCentralCocycle (A ⧸ N) Z)

def baseSection (a : A) : Extension N α := ⟨1, a⟩

@[simp] theorem baseSection_one : baseSection N α 1 = 1 := rfl

theorem baseSection_normal_mul (n : N) (a : A) :
    baseSection N α (n.val * a) = normalInclusion N α n * baseSection N α a := by
  apply Extension.ext
  · change 1 = 1 * 1 * α (QuotientGroup.mk' N n.val) (QuotientGroup.mk' N a)
    have hn : QuotientGroup.mk' N n.val = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
    rw [hn, α.one_left, one_mul, one_mul]
  · rfl

theorem baseSection_mul (a b : A) :
    baseSection N α a * baseSection N α b =
      centralInclusion N α (α (QuotientGroup.mk' N a) (QuotientGroup.mk' N b)) *
        baseSection N α (a * b) := by
  apply Extension.ext
  · change 1 * 1 * α _ _ = (α _ _) * 1 * α (QuotientGroup.mk' N 1) _
    rw [map_one, α.one_left]
    simp only [one_mul, mul_one]
    rfl
  · exact (one_mul (a * b)).symm

/-- The scalar-one section into the quotient by the embedded normal subgroup. -/
def quotientSection (q : A ⧸ N) : Extension N α ⧸ normal N α :=
  QuotientGroup.mk' (normal N α)
    (baseSection N α (InvariantCharacterIntertwiners.representative N q))

@[simp] theorem quotientSection_one : quotientSection N α 1 = 1 := by
  simp [quotientSection]

theorem quotientSection_mk (a : A) :
    quotientSection N α (QuotientGroup.mk' N a) =
      QuotientGroup.mk' (normal N α) (baseSection N α a) := by
  let n := InvariantCharacterIntertwiners.normalPart N a
  let s := InvariantCharacterIntertwiners.representative N (QuotientGroup.mk' N a)
  have hns : n.val * s = a := InvariantCharacterIntertwiners.normalPart_factor N a
  have hn : QuotientGroup.mk' (normal N α) (normalInclusion N α n) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨n, rfl⟩
  change QuotientGroup.mk' (normal N α) (baseSection N α s) = _
  rw [← hns, baseSection_normal_mul, map_mul, hn, one_mul]

theorem quotientSection_mul (q r : A ⧸ N) :
    quotientSection N α q * quotientSection N α r =
      QuotientGroup.mk' (normal N α) (centralInclusion N α (α q r)) *
        quotientSection N α (q * r) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N q
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N r
  rw [← map_mul (QuotientGroup.mk' N), quotientSection_mk, quotientSection_mk,
    quotientSection_mk, ← map_mul, baseSection_mul, map_mul]

variable {U : Type*} [CommGroup U]

def sectionCochain (D : (Extension N α ⧸ normal N α) →* U) (q : A ⧸ N) : U :=
  D (quotientSection N α q)

@[simp] theorem sectionCochain_one (D : (Extension N α ⧸ normal N α) →* U) :
    sectionCochain N α D 1 = 1 := by simp [sectionCochain]

theorem sectionCochain_mk (D : (Extension N α ⧸ normal N α) →* U) (a : A) :
    sectionCochain N α D (QuotientGroup.mk' N a) =
      D (QuotientGroup.mk' (normal N α) (baseSection N α a)) := by
  rw [sectionCochain, quotientSection_mk]

theorem sectionCochain_mul (D : (Extension N α ⧸ normal N α) →* U) (q r : A ⧸ N) :
    sectionCochain N α D q * sectionCochain N α D r =
      D (QuotientGroup.mk' (normal N α) (centralInclusion N α (α q r))) *
        sectionCochain N α D (q * r) := by
  simp only [sectionCochain, ← map_mul, quotientSection_mul]

theorem sectionCochain_isOfFinOrder [Finite A] [Finite Z]
    (D : (Extension N α ⧸ normal N α) →* U) (q : A ⧸ N) :
    IsOfFinOrder (sectionCochain N α D q) :=
  D.isOfFinOrder (isOfFinOrder_of_finite _)

variable {K : Type*} [Field K]

theorem sectionCochain_coboundary (D : (Extension N α ⧸ normal N α) →* Kˣ)
    (ι : Z →* Kˣ) (m : ℤ)
    (hcentral : ∀ z, D (QuotientGroup.mk' (normal N α) (centralInclusion N α z)) = ι z ^ m)
    (q r : A ⧸ N) :
    ProjectiveCochains.coboundary (sectionCochain N α D) q r = ι (α q r) ^ m := by
  rw [ProjectiveCochains.coboundary, sectionCochain_mul, hcentral, mul_div_cancel_right]

end Feit.CentralCocycleExtension
