import Feit.CentralInflationSupplementR11
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center

/-! Literal group hypotheses and the original central quotient in
cla:central-inflation. The quotient retains the full center of N. -/
noncomputable section
namespace Feit.CentralInflationSourceR11
open CentralInflationGeometryR11 CentralInflationSupplementR11

theorem factor_of_sup_top {G : Type*} [Group G] (S U : Subgroup G) [S.Normal]
    (h : S ⊔ U = ⊤) : ∀ a : G, ∃ s : S, ∃ u : U, a = (s : G) * (u : G) := by
  intro a
  have ha : a ∈ S ⊔ U := by rw [h]; trivial
  obtain ⟨s, hs, u, hu, he⟩ := Subgroup.mem_sup_of_normal_left.mp ha
  exact ⟨⟨s, hs⟩, ⟨u, hu⟩, he.symm⟩

variable {N : Type*} [Group N] (A : Subgroup (MulAut N))
  (hA : ∀ n : N, MulAut.conj n ∈ A) (U : Subgroup A)

theorem geometry_of_sup_top (h : innerSubgroup A hA ⊔ U = ⊤)
    (hproper : innerSubgroup A hA ⊓ U < innerSubgroup A hA) :
    MatchedPairGeometry (normal A) (lower A hA U) :=
  geometry A hA U (factor_of_sup_top (innerSubgroup A hA) U h) hproper

theorem innerMap_ker : (innerMap A hA).ker = Subgroup.center N := by
  ext n
  constructor
  · intro hn
    apply Subgroup.mem_center_iff.mpr
    intro t
    have he : innerMap A hA n = 1 := hn
    have ht := congrArg (fun a : A => (a : MulAut N) t) he
    change n * t * n⁻¹ = t at ht
    exact (mul_inv_eq_iff_eq_mul.mp ht).symm
  · intro hn
    change innerMap A hA n = 1
    apply Subtype.ext
    ext t
    change n * t * n⁻¹ = t
    rw [← Subgroup.mem_center_iff.mp hn t, mul_inv_cancel_right]

def preimage : Subgroup N := U.comap (innerMap A hA)

theorem inl_mem_intersection (n : N) :
    SemidirectProduct.inl n ∈ (normal A ⊓ lower A hA U : Subgroup (Ambient A)) ↔
      n ∈ preimage A hA U := by
  constructor
  · intro hn
    have hu := hn.2
    change projection A hA (SemidirectProduct.inl n) ∈ U at hu
    change innerMap A hA n ∈ U
    simpa only [projection_inl] using hu
  · intro hn
    refine ⟨⟨n, rfl⟩, ?_⟩
    change projection A hA (SemidirectProduct.inl n) ∈ U
    change innerMap A hA n ∈ U at hn
    simpa only [projection_inl] using hn

theorem center_le_preimage : Subgroup.center N ≤ preimage A hA U := by
  intro n hn
  have hk : n ∈ (innerMap A hA).ker := by rwa [innerMap_ker]
  change innerMap A hA n ∈ U
  rw [show innerMap A hA n = 1 from hk]
  exact U.one_mem

def preimageMap : preimage A hA U →* (innerSubgroup A hA ⊓ U : Subgroup A) where
  toFun n := ⟨innerMap A hA n, ⟨⟨n, rfl⟩, n.property⟩⟩
  map_one' := Subtype.ext (map_one (innerMap A hA))
  map_mul' n m := Subtype.ext (map_mul (innerMap A hA) (n : N) (m : N))

@[simp] theorem preimageMap_coe (n : preimage A hA U) :
    (preimageMap A hA U n : A) = innerMap A hA n := rfl

theorem preimageMap_surjective : Function.Surjective (preimageMap A hA U) := by
  intro s
  obtain ⟨n, hn⟩ := s.property.1
  have hu : n ∈ preimage A hA U := by
    change innerMap A hA n ∈ U
    rw [hn]
    exact s.property.2
  exact ⟨⟨n, hu⟩, Subtype.ext hn⟩

theorem preimageMap_ker : (preimageMap A hA U).ker =
    (Subgroup.center N).subgroupOf (preimage A hA U) := by
  ext n
  change preimageMap A hA U n = 1 ↔ (n : N) ∈ Subgroup.center N
  rw [← innerMap_ker A hA]
  change preimageMap A hA U n = 1 ↔ innerMap A hA n = 1
  constructor
  · exact fun hn => congrArg Subtype.val hn
  · exact fun hn => Subtype.ext hn

/-- The source quotient is the preimage in N modulo the full original Z(N). -/
def quotientCenterEquiv :
    preimage A hA U ⧸ (Subgroup.center N).subgroupOf (preimage A hA U) ≃*
      (innerSubgroup A hA ⊓ U : Subgroup A) :=
  (QuotientGroup.quotientMulEquivOfEq (preimageMap_ker A hA U).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (preimageMap A hA U)
      (preimageMap_surjective A hA U))

@[simp] theorem quotientCenterEquiv_mk (n : preimage A hA U) :
    quotientCenterEquiv A hA U
      (QuotientGroup.mk' ((Subgroup.center N).subgroupOf (preimage A hA U)) n) =
        preimageMap A hA U n := rfl

end Feit.CentralInflationSourceR11
