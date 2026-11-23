import Feit.PerfectCommutators

/-!
# Concrete product groups in the component construction

These results supply product, central-quotient, and properness steps in
round08 `red:components`. They do not construct universal covers or their
surjection to the manuscript's group. The properness theorem explicitly
requires a nonempty set of components, as needed when choosing a first factor.
-/

namespace Feit

universe u v

variable {ι : Type u} (T : ι → Type v) [∀ i, Group (T i)]

/-- The center of an actual direct product is the product of the centers. -/
theorem componentProduct_center :
    Subgroup.center (∀ i, T i) =
      Subgroup.pi Set.univ (fun i => Subgroup.center (T i)) :=
  Subgroup.center_pi

/-- A finite direct product of perfect groups is perfect. No nonemptiness
hypothesis is needed for this assertion. -/
theorem componentProduct_isPerfect [Finite ι] [∀ i, Group.IsPerfect (T i)] :
    Group.IsPerfect (∀ i, T i) := by
  apply Group.isPerfect_def.mpr
  have h := Subgroup.commutator_pi_pi_of_finite
    (fun i => (⊤ : Subgroup (T i))) (fun i => (⊤ : Subgroup (T i)))
  simpa only [Subgroup.pi_top, ← commutator_def,
    Group.IsPerfect.commutator_eq_top] using h

/-- The coordinatewise quotient map by the centers. -/
def componentCenterQuotientMap :
    (∀ i, T i) →* ∀ i, T i ⧸ Subgroup.center (T i) where
  toFun g i := QuotientGroup.mk' (Subgroup.center (T i)) (g i)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem componentCenterQuotientMap_surjective :
    Function.Surjective (componentCenterQuotientMap T) := by
  classical
  intro q
  choose g hg using fun i => QuotientGroup.mk'_surjective (Subgroup.center (T i)) (q i)
  exact ⟨g, funext hg⟩

theorem componentCenterQuotientMap_ker :
    (componentCenterQuotientMap T).ker = Subgroup.center (∀ i, T i) := by
  ext g
  simp only [MonoidHom.mem_ker, componentCenterQuotientMap, MonoidHom.coe_mk,
    OneHom.coe_mk, funext_iff, Pi.one_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, componentProduct_center, Subgroup.mem_pi,
    Set.mem_univ, forall_const]

/-- Quotienting the product by its center gives the product of the component
quotients, through the coordinatewise map. -/
noncomputable def componentQuotientCenterEquiv :
    (∀ i, T i) ⧸ Subgroup.center (∀ i, T i) ≃*
      ∀ i, T i ⧸ Subgroup.center (T i) :=
  (QuotientGroup.quotientMulEquivOfEq (componentCenterQuotientMap_ker T).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (componentCenterQuotientMap T)
      (componentCenterQuotientMap_surjective T))

section CentralQuotient

variable {G : Type*} [Group G] [Group.IsPerfect G]

/-- A central quotient of a perfect group has exactly the image of the
original center as its center. This uses the proved centralizer theorem. -/
theorem center_central_quotient_eq_map
    (W : Subgroup G) [W.Normal] (hW : W ≤ Subgroup.center G) :
    Subgroup.center (G ⧸ W) = (Subgroup.center G).map (QuotientGroup.mk' W) := by
  have h := centralizer_quotient_eq_map_of_perfect (⊤ : Subgroup G) W
    (hW.trans (Subgroup.center_le_centralizer (G := G) (Set.univ : Set G)))
  simpa only [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective W),
    Subgroup.coe_top, Subgroup.centralizer_univ] using h

/-- Removing a central subgroup and then the resulting center gives the same
group as quotienting the original perfect group by its center. -/
noncomputable def centralQuotientQuotientCenterEquiv
    (W : Subgroup G) [W.Normal] (hW : W ≤ Subgroup.center G) :
    (G ⧸ W) ⧸ Subgroup.center (G ⧸ W) ≃* G ⧸ Subgroup.center G :=
  (QuotientGroup.quotientMulEquivOfEq (center_central_quotient_eq_map W hW)).trans
    (QuotientGroup.quotientQuotientEquivQuotient W (Subgroup.center G) hW)

end CentralQuotient

/-- A central quotient of a finite product of perfect components is perfect. -/
theorem componentCentralQuotient_isPerfect [Finite ι] [∀ i, Group.IsPerfect (T i)]
    (W : Subgroup (∀ i, T i)) [W.Normal] : Group.IsPerfect ((∀ i, T i) ⧸ W) := by
  letI : Group.IsPerfect (∀ i, T i) := componentProduct_isPerfect T
  infer_instance

/-- The concrete central quotient `T^d/W` modulo its center has precisely
the component center quotients as direct factors. -/
noncomputable def componentCentralQuotientCenterEquiv
    [Finite ι] [∀ i, Group.IsPerfect (T i)]
    (W : Subgroup (∀ i, T i)) [W.Normal]
    (hW : W ≤ Subgroup.pi Set.univ (fun i => Subgroup.center (T i))) :
    ((∀ i, T i) ⧸ W) ⧸ Subgroup.center ((∀ i, T i) ⧸ W) ≃*
      ∀ i, T i ⧸ Subgroup.center (T i) := by
  letI : Group.IsPerfect (∀ i, T i) := componentProduct_isPerfect T
  have hcentral : W ≤ Subgroup.center (∀ i, T i) := by
    rwa [componentProduct_center]
  exact (centralQuotientQuotientCenterEquiv W hcentral).trans
    (componentQuotientCenterEquiv T)

section Properness

variable {A : Type*} [Group A]

/-- A nonempty product of one proper subgroup remains proper. The nonempty
condition is essential: the product indexed by the empty type is trivial. -/
theorem componentSubgroup_ne_top [Nonempty ι]
    (M : Subgroup A) (hM : M ≠ ⊤) :
    (Subgroup.pi Set.univ (fun _ : ι => M)) ≠ ⊤ := by
  classical
  intro htop
  apply hM
  apply top_unique
  intro x _
  have hx : (fun _ : ι => x) ∈ Subgroup.pi Set.univ (fun _ : ι => M) := by
    rw [htop]
    trivial
  exact hx (Classical.choice (inferInstance : Nonempty ι)) (Set.mem_univ _)

/-- A proper subgroup stays proper after quotienting by a kernel it contains. -/
theorem subgroup_quotient_map_ne_top
    (M W : Subgroup A) [W.Normal] (hM : M ≠ ⊤) (hW : W ≤ M) :
    M.map (QuotientGroup.mk' W) ≠ ⊤ := by
  intro htop
  have h := congrArg (Subgroup.comap (QuotientGroup.mk' W)) htop
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left hW,
    Subgroup.comap_top] at h
  exact hM h

/-- The subgroup `M^d/W` is proper in `T^d/W`, with the manuscript's central
kernel containment represented by an actual inclusion into the product. -/
theorem componentSubgroup_quotient_map_ne_top [Nonempty ι]
    (M : Subgroup A) (hM : M ≠ ⊤) (W : Subgroup (ι → A)) [W.Normal]
    (hW : W ≤ Subgroup.pi Set.univ (fun _ : ι => M)) :
    (Subgroup.pi Set.univ (fun _ : ι => M)).map (QuotientGroup.mk' W) ≠ ⊤ :=
  subgroup_quotient_map_ne_top _ W (componentSubgroup_ne_top M hM) hW

end Properness

end Feit
