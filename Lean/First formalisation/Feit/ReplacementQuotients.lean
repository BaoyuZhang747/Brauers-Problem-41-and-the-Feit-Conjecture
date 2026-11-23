import Feit.LadischReplacementInput
import Mathlib.GroupTheory.Nilpotent

/-!
# Actual quotient transport in the primitive replacement

These are group-theoretic consequences of the replacement quotient
isomorphism and `A = V Z`. They derive the displayed equivalence
`V / (L intersect V) = A / L = G / L0`; no nilpotent action is assumed.
-/

noncomputable section
namespace Feit.ReplacementQuotients

variable {G A : Type*} [Group G] [Group A]
  (Z₀ : Subgroup G) [Z₀.Normal] (Z : Subgroup A) [Z.Normal]
  (e : A ⧸ Z ≃* G ⧸ Z₀) (L₀ : Subgroup G) [L₀.Normal] (hZL : Z₀ ≤ L₀)

/-- The actual map from the replacement group to the original upper quotient. -/
def targetMap : A →* G ⧸ L₀ :=
  (QuotientGroup.map Z₀ L₀ (MonoidHom.id G) hZL).comp
    (e.toMonoidHom.comp (QuotientGroup.mk' Z))

theorem targetMap_surjective : Function.Surjective (targetMap Z₀ Z e L₀ hZL) := by
  have hm : Function.Surjective (QuotientGroup.map Z₀ L₀ (MonoidHom.id G) hZL) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective L₀ q
    exact ⟨QuotientGroup.mk' Z₀ g, rfl⟩
  exact hm.comp (e.surjective.comp (QuotientGroup.mk'_surjective Z))

/-- The actual corresponding subgroup, expressed by the original quotient
subgroup correspondence used in the published replacement. -/
def correspondingSubgroup : Subgroup A :=
  ((L₀.map (QuotientGroup.mk' Z₀)).comap e.toMonoidHom).comap (QuotientGroup.mk' Z)

instance correspondingSubgroup_normal : (correspondingSubgroup Z₀ Z e L₀).Normal := by
  unfold correspondingSubgroup
  let := Subgroup.Normal.map (inferInstance : L₀.Normal)
    (QuotientGroup.mk' Z₀) (QuotientGroup.mk'_surjective Z₀)
  infer_instance

theorem targetMap_kernel :
    (targetMap Z₀ Z e L₀ hZL).ker = correspondingSubgroup Z₀ Z e L₀ := by
  have hk : (QuotientGroup.map Z₀ L₀ (MonoidHom.id G) hZL).ker =
      L₀.map (QuotientGroup.mk' Z₀) := by
    simpa using QuotientGroup.ker_map Z₀ L₀ (MonoidHom.id G) hZL
  rw [targetMap, ← MonoidHom.comap_ker, hk]
  rfl

include hZL in
theorem kernel_le_corresponding : Z ≤ correspondingSubgroup Z₀ Z e L₀ := by
  rw [← targetMap_kernel Z₀ Z e L₀ hZL]
  intro z hz
  have hz1 : QuotientGroup.mk' Z z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
  change QuotientGroup.map Z₀ L₀ (MonoidHom.id G) hZL (e (QuotientGroup.mk' Z z)) = 1
  rw [hz1, map_one, map_one]

/-- Quotient transport derived from the actual first isomorphism theorem. -/
def correspondingQuotientEquiv :
    A ⧸ correspondingSubgroup Z₀ Z e L₀ ≃* G ⧸ L₀ :=
  (QuotientGroup.quotientMulEquivOfEq (targetMap_kernel Z₀ Z e L₀ hZL).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (targetMap Z₀ Z e L₀ hZL)
      (targetMap_surjective Z₀ Z e L₀ hZL))

section Product

variable (V : Subgroup A) (L : Subgroup A) [L.Normal]
  (hVZ : V ⊔ Z = ⊤) (hZL' : Z ≤ L)

def subgroupQuotientMap : V →* A ⧸ L := (QuotientGroup.mk' L).comp V.subtype

include hVZ hZL' in
theorem subgroupQuotientMap_surjective : Function.Surjective (subgroupQuotientMap V L) := by
  intro q
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective L q
  have ha : a ∈ V ⊔ Z := by rw [hVZ]; trivial
  obtain ⟨v, hv, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp ha
  refine ⟨⟨v, hv⟩, ?_⟩
  have hz1 : QuotientGroup.mk' L z = 1 := (QuotientGroup.eq_one_iff z).mpr (hZL' hz)
  change QuotientGroup.mk' L v = QuotientGroup.mk' L (v * z)
  rw [map_mul, hz1, mul_one]

theorem subgroupQuotientMap_kernel : (subgroupQuotientMap V L).ker = L.subgroupOf V := by
  rw [subgroupQuotientMap, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  rfl

def productQuotientEquiv : V ⧸ L.subgroupOf V ≃* A ⧸ L :=
  (QuotientGroup.quotientMulEquivOfEq (subgroupQuotientMap_kernel V L).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (subgroupQuotientMap V L)
      (subgroupQuotientMap_surjective Z V L hVZ hZL'))

end Product

/-- The full primitive-reduction quotient comparison, derived solely from
the replacement quotient isomorphism and its actual product geometry. -/
def replacementQuotientEquiv (V : Subgroup A) (hVZ : V ⊔ Z = ⊤) :
    V ⧸ (correspondingSubgroup Z₀ Z e L₀).subgroupOf V ≃* G ⧸ L₀ :=
  (productQuotientEquiv Z V _ hVZ (kernel_le_corresponding Z₀ Z e L₀ hZL)).trans
    (correspondingQuotientEquiv Z₀ Z e L₀ hZL)

include hZL in
theorem replacementQuotient_nilpotent (V : Subgroup A) (hVZ : V ⊔ Z = ⊤)
    [Group.IsNilpotent (G ⧸ L₀)] :
    Group.IsNilpotent (V ⧸ (correspondingSubgroup Z₀ Z e L₀).subgroupOf V) :=
  Group.nilpotent_of_mulEquiv (replacementQuotientEquiv Z₀ Z e L₀ hZL V hVZ).symm

end Feit.ReplacementQuotients
