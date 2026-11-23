import Feit.PerfectCommutators

/-!
# The proper-normalizer step for central two-defect

This is the finite-group precursor in round08 `central_defect.tex`, lines
87–98 (`fin:central-two-defect`). The source has a perfect normal subgroup
`T`, a defect group `D`, and `T ∩ D = Z(T)`. We need only containment in
the embedded center of `T`, and do not need finiteness or a block hypothesis.

The actual conjugation defect is shown to lie in `T ∩ D`. The previously
proved `centralDefectHom` then makes it a homomorphism into `Z(T)`, which
perfectness kills. Thus normalization forces `D` to centralize `T`.
The source's nontrivial outer action supplies the noncentrality premise in
the properness corollaries. No block correspondence is proved here.
-/

namespace Feit.CentralDefectProperNormalizerR2

variable {E : Type*} [Group E]

/-- If `T` normalizes `D`, the actual conjugation defect on `T` lies in
its center, since its ambient value lies in `T ∩ D`. -/
theorem conjugation_defect_mem_center
    (T D : Subgroup E) [T.Normal]
    (hcentral : T ⊓ D ≤ (Subgroup.center T).map T.subtype)
    (hnormalizes : T ≤ Subgroup.normalizer D) (d : D) (t : T) :
    t⁻¹ * Feit.subgroupConjugation T (d : E)
      (Subgroup.le_normalizer_of_normal d.property) t ∈ Subgroup.center T := by
  let q : T := t⁻¹ * Feit.subgroupConjugation T (d : E)
    (Subgroup.le_normalizer_of_normal d.property) t
  have hconj : (t : E)⁻¹ * (d : E) * (t : E) ∈ D :=
    (Subgroup.mem_normalizer_iff''.mp (hnormalizes t.property) (d : E)).mp
      d.property
  have hqD : (q : E) ∈ D := by
    change (t : E)⁻¹ * ((d : E) * (t : E) * (d : E)⁻¹) ∈ D
    simpa only [mul_assoc] using D.mul_mem hconj (D.inv_mem d.property)
  obtain ⟨z, hz, hzq⟩ := hcentral ⟨q.property, hqD⟩
  have heq : z = q := Subtype.ext hzq
  change q ∈ Subgroup.center T
  exact heq ▸ hz

/-- A subgroup normalized by a perfect normal subgroup and meeting it
centrally must centralize it. The central-defect homomorphism, rather than
the desired centralization implication, is used in the proof. -/
theorem le_centralizer_of_normalizes
    (T D : Subgroup E) [T.Normal] [Group.IsPerfect T]
    (hcentral : T ⊓ D ≤ (Subgroup.center T).map T.subtype)
    (hnormalizes : T ≤ Subgroup.normalizer D) : D ≤ Subgroup.centralizer T := by
  intro d hd
  exact Feit.mem_centralizer_of_perfect_central_defect T d
    (Subgroup.le_normalizer_of_normal hd)
    (conjugation_defect_mem_center T D hcentral hnormalizes ⟨d, hd⟩)

/-- The literal source subgroup `N_T(D) = T ∩ N_E(D)` is proper if `D`
does not centralize the perfect normal subgroup `T`. -/
theorem normalizer_intersection_lt
    (T D : Subgroup E) [T.Normal] [Group.IsPerfect T]
    (hcentral : T ⊓ D ≤ (Subgroup.center T).map T.subtype)
    (hnoncentral : ¬ D ≤ Subgroup.centralizer T) :
    T ⊓ Subgroup.normalizer D < T := by
  refine lt_of_le_of_ne inf_le_left ?_
  intro heq
  apply hnoncentral
  apply le_centralizer_of_normalizes T D hcentral
  rw [← heq]
  exact inf_le_right

/-- The same properness statement as a subgroup of `T` itself. -/
theorem normalizer_subgroupOf_lt_top
    (T D : Subgroup E) [T.Normal] [Group.IsPerfect T]
    (hcentral : T ⊓ D ≤ (Subgroup.center T).map T.subtype)
    (hnoncentral : ¬ D ≤ Subgroup.centralizer T) :
    (Subgroup.normalizer D).subgroupOf T < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro heq
  exact hnoncentral (le_centralizer_of_normalizes T D hcentral
    (Subgroup.subgroupOf_eq_top.mp heq))

end Feit.CentralDefectProperNormalizerR2
