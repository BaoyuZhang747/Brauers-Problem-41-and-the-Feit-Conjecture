import Feit.OuterActions

/-!
# Subgroup geometry for the normal-base argument

This file proves the group and index identities in round08 `red:normal-base`.
The subgroup `U` is an actual preimage under conjugation, intersected with `V`.
Its normalization by `Z` is proved from the action. No character, Mackey,
irreducibility, or field correspondence theorem is assumed or asserted here.
-/

namespace Feit.NormalBase

variable {A : Type*} [Group A]

/-- The subgroup of `V` whose actual action on `N` belongs to `B`. -/
def actionPreimage (V N : Subgroup A) [N.Normal] (B : Subgroup (MulAut N)) : Subgroup A :=
  V ⊓ B.comap (conjugationAction N)

theorem actionPreimage_le (V N : Subgroup A) [N.Normal] (B : Subgroup (MulAut N)) :
    actionPreimage V N B ≤ V := inf_le_left

theorem centralizer_inf_le_actionPreimage
    (V N : Subgroup A) [N.Normal] (B : Subgroup (MulAut N)) :
    V ⊓ Subgroup.centralizer N ≤ actionPreimage V N B := by
  intro g hg
  refine ⟨hg.1, ?_⟩
  have hker : g ∈ (conjugationAction N).ker := by
    rw [conjugationAction_ker]
    exact hg.2
  change conjugationAction N g ∈ B
  rw [MonoidHom.mem_ker.mp hker]
  exact B.one_mem

theorem intersection_le_actionPreimage
    (V Z N : Subgroup A) [N.Normal] (B : Subgroup (MulAut N))
    (hZ : Z ≤ Subgroup.centralizer N) : V ⊓ Z ≤ actionPreimage V N B :=
  (inf_le_inf_left V hZ).trans (centralizer_inf_le_actionPreimage V N B)

/-- The preimage is normalized by `Z` because the action of every element
of `Z` is trivial. Normalization of `V` by `Z` suffices. -/
theorem le_normalizer_actionPreimage
    (V Z N : Subgroup A) [N.Normal] (B : Subgroup (MulAut N))
    (hV : Z ≤ Subgroup.normalizer V) (hZ : Z ≤ Subgroup.centralizer N) :
    Z ≤ Subgroup.normalizer (actionPreimage V N B) := by
  intro z hz
  have hzmap : conjugationAction N z = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [conjugationAction_ker]
    exact hZ hz
  apply Subgroup.mem_normalizer_iff.mpr
  intro v
  change (v ∈ V ∧ conjugationAction N v ∈ B) ↔
    (z * v * z⁻¹ ∈ V ∧ conjugationAction N (z * v * z⁻¹) ∈ B)
  rw [map_mul, map_mul, map_inv, hzmap]
  simp only [inv_one, one_mul, mul_one]
  exact and_congr (Subgroup.mem_normalizer_iff.mp (hV hz) v) Iff.rfl

theorem actionPreimage_normal_in_product
    (V Z N : Subgroup A) [N.Normal] (B : Subgroup (MulAut N))
    (hV : Z ≤ Subgroup.normalizer V) (hZ : Z ≤ Subgroup.centralizer N) :
    ((actionPreimage V N B).subgroupOf (actionPreimage V N B ⊔ Z)).Normal := by
  rw [sup_comm (actionPreimage V N B) Z]
  exact Subgroup.normal_subgroupOf_sup_of_le_normalizer
    (le_normalizer_actionPreimage V Z N B hV hZ)

/-- The product with a normal subgroup consists literally of products. -/
theorem mem_product_iff (U Z : Subgroup A) [Z.Normal] (a : A) :
    a ∈ U ⊔ Z ↔ ∃ u ∈ U, ∃ z ∈ Z, u * z = a :=
  Subgroup.mem_sup_of_normal_right

/-- The intersection identity `UZ ∩ V = U`, with the common intersection
contained in `U`. No normality of `U` in the ambient group is needed. -/
theorem product_inf_eq (U V Z : Subgroup A) [Z.Normal]
    (hUV : U ≤ V) (hC : V ⊓ Z ≤ U) : (U ⊔ Z) ⊓ V = U := by
  apply le_antisymm
  · rintro g ⟨hg, hgV⟩
    obtain ⟨u, hu, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    have hzV : z ∈ V := (V.mul_mem_cancel_left (hUV hu)).mp hgV
    exact U.mul_mem hu (hC ⟨hzV, hz⟩)
  · intro u hu
    exact ⟨Subgroup.mem_sup_left hu, hUV hu⟩

theorem inf_eq_common_intersection (U V Z : Subgroup A)
    (hUV : U ≤ V) (hC : V ⊓ Z ≤ U) : U ⊓ Z = V ⊓ Z :=
  le_antisymm (inf_le_inf_right Z hUV) (le_inf hC inf_le_right)

/-- The subgroup index identity for products with `Z`, valid even before
specializing `VZ` to the whole group. -/
theorem product_relIndex_eq (U V Z : Subgroup A) [Z.Normal]
    (hUV : U ≤ V) (hC : V ⊓ Z ≤ U) :
    (U ⊔ Z).relIndex (V ⊔ Z) = U.relIndex V := by
  let q := QuotientGroup.mk' Z
  calc
    (U ⊔ Z).relIndex (V ⊔ Z) = (U.map q).relIndex (V.map q) := by
      simpa only [q, QuotientGroup.ker_mk'] using
        (Subgroup.relIndex_map_map q U V).symm
    _ = ((U.map q).comap q).relIndex V := (Subgroup.relIndex_comap _ q V).symm
    _ = U.relIndex V := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk',
        ← Subgroup.inf_relIndex_right (U ⊔ Z) V, product_inf_eq U V Z hUV hC]

theorem product_index_eq (U V Z : Subgroup A) [Z.Normal]
    (hUV : U ≤ V) (hC : V ⊓ Z ≤ U) (hA : V ⊔ Z = ⊤) :
    (U ⊔ Z).index = U.relIndex V := by
  simpa only [hA, Subgroup.relIndex_top_right] using product_relIndex_eq U V Z hUV hC

/-- If `Z` normalizes `U`, the induction index from `U` to `UZ` is the index
of the common intersection in `Z`. -/
theorem induction_relIndex_eq (U V Z : Subgroup A)
    (hUV : U ≤ V) (hC : V ⊓ Z ≤ U) (hnorm : Z ≤ Subgroup.normalizer U) :
    U.relIndex (U ⊔ Z) = (V ⊓ Z).relIndex Z := by
  let : (U.subgroupOf Z).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer hnorm
  let : (U.subgroupOf (Z ⊔ U)).Normal :=
    Subgroup.normal_subgroupOf_sup_of_le_normalizer hnorm
  have h := Nat.card_congr
    (QuotientGroup.quotientInfEquivProdNormalizerQuotient Z U hnorm).toEquiv
  have hindex : U.relIndex (U ⊔ Z) = U.relIndex Z := by
    rw [sup_comm U Z]
    exact h.symm
  rw [hindex, ← Subgroup.inf_relIndex_right U Z,
    inf_eq_common_intersection U V Z hUV hC]

/-- The ambient induction index has the same expression `|Z:C|`. -/
theorem ambient_induction_index_eq (V Z : Subgroup A) [V.Normal]
    (hA : V ⊔ Z = ⊤) : V.index = (V ⊓ Z).relIndex Z := by
  have h := induction_relIndex_eq V V Z le_rfl inf_le_left
    (show Z ≤ Subgroup.normalizer V from Subgroup.le_normalizer_of_normal)
  simpa only [hA, Subgroup.relIndex_top_right] using h

/-- The centralizer in `A=VZ` is exactly `C_V(N) Z`. -/
theorem centralizer_eq_product (V Z N : Subgroup A) [Z.Normal]
    (hA : V ⊔ Z = ⊤) (hZ : Z ≤ Subgroup.centralizer N) :
    Subgroup.centralizer N = (V ⊓ Subgroup.centralizer N) ⊔ Z := by
  apply le_antisymm
  · intro g hg
    have hgA : g ∈ V ⊔ Z := by rw [hA]; trivial
    obtain ⟨v, hv, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hgA
    have hzC : z ∈ Subgroup.centralizer (N : Set A) := hZ hz
    have hvC : v ∈ Subgroup.centralizer N :=
      ((Subgroup.centralizer (N : Set A)).mul_mem_cancel_right hzC).mp hg
    exact Subgroup.mul_mem_sup ⟨hv, hvC⟩ hz
  · exact sup_le inf_le_right hZ

theorem centralizer_le_product_actionPreimage
    (V Z N : Subgroup A) [Z.Normal] [N.Normal] (B : Subgroup (MulAut N))
    (hA : V ⊔ Z = ⊤) (hZ : Z ≤ Subgroup.centralizer N) :
    Subgroup.centralizer N ≤ actionPreimage V N B ⊔ Z := by
  rw [centralizer_eq_product V Z N hA hZ]
  exact sup_le_sup_right (centralizer_inf_le_actionPreimage V N B) Z

/-- The equality `UZ=UT` in the final Mackey comparison, with `T=C_A(N)`. -/
theorem product_centralizer_eq_product
    (U V Z N : Subgroup A) [Z.Normal]
    (hD : V ⊓ Subgroup.centralizer N ≤ U)
    (hA : V ⊔ Z = ⊤) (hZ : Z ≤ Subgroup.centralizer N) :
    U ⊔ Subgroup.centralizer N = U ⊔ Z := by
  rw [centralizer_eq_product V Z N hA hZ, ← sup_assoc, sup_of_le_left hD]

/-- The equality `U ∩ T = V ∩ T = D_V` needed for the two inductions. -/
theorem inf_centralizer_eq (U V N : Subgroup A)
    (hUV : U ≤ V) (hD : V ⊓ Subgroup.centralizer N ≤ U) :
    U ⊓ Subgroup.centralizer N = V ⊓ Subgroup.centralizer N :=
  le_antisymm (inf_le_inf_right _ hUV) (le_inf hD inf_le_right)

/-- Intermediate subgroups containing `C=V∩Z` are normalized by `Z`.
This is derived from normality of `V,Z`, not assumed as extra geometry. -/
theorem intermediate_le_normalizer (J V Z : Subgroup A) [V.Normal] [Z.Normal]
    (hJV : J ≤ V) (hC : V ⊓ Z ≤ J) : Z ≤ Subgroup.normalizer J := by
  apply Subgroup.le_normalizer_iff_commutator_le_left.mpr
  exact ((Subgroup.commutator_mono hJV le_rfl).trans
    (Subgroup.commutator_le_inf V Z)).trans hC

theorem intermediate_inf_eq (J V Z : Subgroup A)
    (hJV : J ≤ V) (hC : V ⊓ Z ≤ J) : J ⊓ Z = V ⊓ Z :=
  inf_eq_common_intersection J V Z hJV hC

/-- The relative subgroup index for the intermediate version of normal-base. -/
theorem intermediate_product_relIndex_eq
    (J U V Z : Subgroup A) [Z.Normal]
    (hJV : J ≤ V) (hCJ : V ⊓ Z ≤ J) (hCU : V ⊓ Z ≤ U) :
    ((J ⊓ U) ⊔ Z).relIndex (J ⊔ Z) = (J ⊓ U).relIndex J := by
  apply product_relIndex_eq _ J Z inf_le_left
  rw [intermediate_inf_eq J V Z hJV hCJ]
  exact le_inf hCJ hCU

/-- The ambient group is also the product of `V` with the actual centralizer,
as required by the final restriction calculation. -/
theorem sup_centralizer_eq_top (V Z N : Subgroup A)
    (hA : V ⊔ Z = ⊤) (hZ : Z ≤ Subgroup.centralizer N) :
    V ⊔ Subgroup.centralizer N = ⊤ := by
  apply top_unique
  rw [← hA]
  exact sup_le_sup_left hZ V

/-- The centralizer in the intermediate ambient product `JZ`, expressed as
a subgroup of the original ambient group. -/
theorem product_inf_centralizer_eq (J Z N : Subgroup A) [Z.Normal]
    (hZ : Z ≤ Subgroup.centralizer N) :
    (J ⊔ Z) ⊓ Subgroup.centralizer N = (J ⊓ Subgroup.centralizer N) ⊔ Z := by
  apply le_antisymm
  · rintro g ⟨hg, hgC⟩
    obtain ⟨j, hj, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    have hzC : z ∈ Subgroup.centralizer (N : Set A) := hZ hz
    have hjC : j ∈ Subgroup.centralizer (N : Set A) :=
      ((Subgroup.centralizer (N : Set A)).mul_mem_cancel_right hzC).mp hgC
    exact Subgroup.mul_mem_sup ⟨hj, hjC⟩ hz
  · exact sup_le (inf_le_inf_right _ le_sup_left)
      (le_inf le_sup_right hZ)

/-- The two degree indices in normal-base are equal to the same concrete
index `|Z : V ∩ Z|`; all properties of the action preimage are discharged. -/
theorem actionPreimage_common_induction_indices
    (V Z N : Subgroup A) [V.Normal] [N.Normal] (B : Subgroup (MulAut N))
    (hA : V ⊔ Z = ⊤) (hZ : Z ≤ Subgroup.centralizer N) :
    V.index = (V ⊓ Z).relIndex Z ∧
      (actionPreimage V N B).relIndex (actionPreimage V N B ⊔ Z) =
        (V ⊓ Z).relIndex Z := by
  refine ⟨ambient_induction_index_eq V Z hA, ?_⟩
  exact induction_relIndex_eq _ V Z (actionPreimage_le V N B)
    (intersection_le_actionPreimage V Z N B hZ)
    (le_normalizer_actionPreimage V Z N B Subgroup.le_normalizer_of_normal hZ)

/-- The index formula specialized to the constructed action preimage. -/
theorem actionPreimage_product_index
    (V Z N : Subgroup A) [Z.Normal] [N.Normal] (B : Subgroup (MulAut N))
    (hA : V ⊔ Z = ⊤) (hZ : Z ≤ Subgroup.centralizer N) :
    (actionPreimage V N B ⊔ Z).index = (actionPreimage V N B).relIndex V :=
  product_index_eq _ V Z (actionPreimage_le V N B)
    (intersection_le_actionPreimage V Z N B hZ) hA

end Feit.NormalBase
