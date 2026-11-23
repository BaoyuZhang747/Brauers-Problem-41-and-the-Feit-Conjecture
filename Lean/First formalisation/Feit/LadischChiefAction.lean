import Feit.ReplacementChiefTransitivity
import Feit.ReplacementChiefQuotients
import Feit.LadischChiefGeometry
import Feit.LadischForwardTransport
import Feit.SolvableResidualChiefFactor

/-! # The concrete action packet for the selected original chief factor

Every group in this packet is constructed from the selected original chief
factor and the actual Ladisch replacement. Normality, perfectness, the center
quotient, transitivity, centralization by Z and the outer quotient are proved.
No character or matched-pair conclusion occurs among the inputs.
-/

noncomputable section
namespace Feit.SolvableResidualChiefFactor.Data
open ReplacementQuotients ReplacementChiefGeometry

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
  (E : SolvableResidualChiefFactor.Data G)
  {η₀ : OrdinaryIrreducibleCharacter E.Z}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : LadischReplacement.Data E.Z η₀ Z η)

attribute [local instance] LadischReplacement.Data.normal_V

abbrev replacementUpper : Subgroup A :=
  correspondingSubgroup E.Z Z D.quotientEquiv (solvableResidual G)

theorem replacementUpper_eq_forwardSubgroup :
    E.replacementUpper D = D.forwardSubgroup (solvableResidual G) := rfl

abbrev replacementNormal : Subgroup D.V :=
  (D.chiefDerived (E.replacementUpper D)).subgroupOf D.V

abbrev replacementCentral : Subgroup D.V := D.C.subgroupOf D.V

theorem replacement_Z_le_upper : Z ≤ E.replacementUpper D :=
  kernel_le_corresponding E.Z Z D.quotientEquiv (solvableResidual G) E.strict.le

local instance replacementSectionPerfect :
    Group.IsPerfect (E.replacementUpper D ⧸ Z.subgroupOf (E.replacementUpper D)) :=
  correspondingSection_perfect E.Z Z D.quotientEquiv (solvableResidual G)

instance replacementNormal_perfect : Group.IsPerfect (E.replacementNormal D) := by
  let := D.chiefDerived_perfect (E.replacementUpper D) (E.replacement_Z_le_upper D)
  let eN := Subgroup.subgroupOfEquivOfLe
    ((derived_le D.V (E.replacementUpper D)).trans inf_le_right)
  exact Group.IsPerfect.ofSurjective (f := eN.symm.toMonoidHom) eN.symm.surjective

theorem replacementNormal_map : (E.replacementNormal D).map D.V.subtype =
    D.chiefDerived (E.replacementUpper D) := by
  rw [Subgroup.subgroupOf_map_subtype,
    inf_eq_left.mpr ((derived_le D.V (E.replacementUpper D)).trans inf_le_right)]

theorem replacement_Z_centralizes :
    Z ≤ Subgroup.centralizer ((E.replacementNormal D).map D.V.subtype : Set A) := by
  rw [E.replacementNormal_map D]
  exact D.Z_centralizes_chiefDerived (E.replacementUpper D) (E.replacement_Z_le_upper D)

theorem replacementCentral_centralizes :
    E.replacementCentral D ≤ Subgroup.centralizer (E.replacementNormal D : Set D.V) := by
  intro c hc n _
  exact Subgroup.mem_center_iff.mp (D.central_C ⟨c, hc⟩) n

/-- The exact isomorphism to the selected simple direct power. -/
def replacementCenterQuotientEquiv :
    E.replacementNormal D ⧸ Subgroup.center (E.replacementNormal D) ≃*
      (Fin E.power.d → E.simpleFactor.Carrier) :=
  ReplacementChiefTransitivity.quotientEquiv E.factor_nonabelian E.Z
    (solvableResidual G) E.strict.le Z D.V D.quotientEquiv D.V_sup_Z
    D.intersection_centralizes_V E.quotientEquiv

theorem replacement_permutation_transitive (i j : Fin E.power.d) :
    ∃ v : D.V, ComponentMatchedAssembly.quotientPermutation E.simpleFactor.nonabelian
      (ComponentMatchedAssembly.centerQuotientProjection (E.replacementCenterQuotientEquiv D))
      (ComponentMatchedAssembly.centerQuotientProjection_central _)
      (conjugationImage (E.replacementNormal D))
      (ComponentMatchedAssembly.centerQuotientProjection_surjective _)
      ((conjugationAction (E.replacementNormal D)).rangeRestrict v) i = j :=
  ReplacementChiefTransitivity.permutation_transitive E.factor_nonabelian E.Z
    (solvableResidual G) E.strict.le Z D.V D.quotientEquiv D.V_sup_Z
    D.intersection_centralizes_V E.quotientEquiv E.action_simple i j

/-- The original nilpotent quotient, before the further quotient by the
full centralizer in the outer-action construction. -/
def replacementOuterDomainEquiv :
    D.V ⧸ (E.replacementNormal D ⊔ E.replacementCentral D) ≃* G ⧸ solvableResidual G :=
  (QuotientGroup.quotientMulEquivOfEq
    (by simp only [replacementNormal, replacementCentral, LadischReplacement.Data.chiefDerived,
      ReplacementChiefGeometry.C, D.V_inf_Z])).trans
    (chiefOuterDomainEquiv E.Z Z D.quotientEquiv (solvableResidual G) E.strict.le D.V D.V_sup_Z)

theorem replacementOuterDomain_nilpotent [Group.IsNilpotent (G ⧸ solvableResidual G)] :
    Group.IsNilpotent (D.V ⧸ (E.replacementNormal D ⊔ E.replacementCentral D)) :=
  Group.nilpotent_of_mulEquiv (E.replacementOuterDomainEquiv D).symm

end Feit.SolvableResidualChiefFactor.Data
