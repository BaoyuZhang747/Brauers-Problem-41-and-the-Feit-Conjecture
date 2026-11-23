import Feit.ChiefQuotientAction
import Feit.ChiefFactorRealization

/-!
# The chief factor above the actual solvable residual

The residual, the maximal original-group-normal subgroup, the quotient
action, nontriviality, perfectness, nonabelian simple factor, transitivity,
and actual normal-subgroup factor evidence are constructed. The sole
unproved background input is the explicitly named standard finite
characteristically-simple decomposition theorem.
-/

noncomputable section
namespace Feit.SolvableResidualChiefFactor

open ChiefFactorStructure

universe u
variable (G : Type u) [Group G] [Finite G]

/-- Output of the chief-factor construction. The subgroup is normal in the
original group, not merely in its solvable residual. -/
structure Data where
  Z : Subgroup G
  normal_Z : Z.Normal
  strict : Z < solvableResidual G
  maximality : ∀ K : Subgroup G, K.Normal → Z ≤ K → K < solvableResidual G → K = Z
  power : letI := normal_Z
    SimplePower (solvableResidual G ⧸ Z.subgroupOf (solvableResidual G))

attribute [instance] Data.normal_Z

theorem exists_data (hstructure : FiniteCharacteristicallySimpleInput.{u})
    (hR : solvableResidual G ≠ ⊥) : Nonempty (Data G) := by
  obtain ⟨Z, hZ, hZR, hmax⟩ := exists_maximal_normal_below_solvableResidual G hR
  letI := hZ
  letI := ChiefQuotient.quotient_nontrivial (solvableResidual G) Z hZR
  have hmin : IsActionSimple (ChiefQuotient.action (solvableResidual G) Z) :=
    ChiefQuotient.invariant_eq_bot_or_top (solvableResidual G) Z hZR hmax
  obtain ⟨D⟩ := exists_simplePower_of_actionSimple hstructure
    (ChiefQuotient.action (solvableResidual G) Z) hmin
  exact ⟨⟨Z, hZ, hZR, hmax, D⟩⟩

theorem exists_data_of_not_solvable (hstructure : FiniteCharacteristicallySimpleInput.{u})
    (hG : ¬ Group.IsSolvable G) : Nonempty (Data G) :=
  exists_data G hstructure (fun h => hG ((solvableResidual_eq_bot_iff G).mp h))

namespace Data

variable {G} (D : Data G)

theorem action_simple : IsActionSimple (ChiefQuotient.action (solvableResidual G) D.Z) :=
  ChiefQuotient.invariant_eq_bot_or_top (solvableResidual G) D.Z D.strict D.maximality

/-- The actual nonabelian finite simple group supplied to later source conditions. -/
def simpleFactor : NonabelianFiniteSimpleGroup.{u} := D.power.simpleFactor

theorem factor_nonabelian : ∃ x y : D.power.S, x * y ≠ y * x := D.power.factor_nonabelian

/-- The actual positive number of factors, with its positivity already proved. -/
theorem positive : 0 < D.power.d := D.power.positive

/-- The actual quotient of the residual is the indicated simple direct power. -/
def quotientEquiv : (solvableResidual G ⧸ D.Z.subgroupOf (solvableResidual G)) ≃*
    (Fin D.power.d → D.power.S) := D.power.equiv

/-- The ambient conjugation action, including its derived coordinate permutation. -/
def permutation : G →* Equiv.Perm (Fin D.power.d) :=
  D.power.coordinatePermutation (ChiefQuotient.action (solvableResidual G) D.Z)

theorem permutation_transitive (i j : Fin D.power.d) :
    ∃ g : G, D.permutation g i = j :=
  D.power.coordinatePermutation_transitive (ChiefQuotient.action (solvableResidual G) D.Z)
    D.action_simple i j

/-- A literal simple quotient of a normal subgroup of the original group;
this is the concrete factor evidence for the chief constituent. -/
theorem normal_simple_factor_witness :
    ∃ H : Subgroup G, H.Normal ∧
      ∃ K : Subgroup H, ∃ _ : K.Normal, Nonempty (H ⧸ K ≃* D.simpleFactor.Carrier) :=
  D.power.normal_simple_factor_witness (solvableResidual G)
    (QuotientGroup.mk' (D.Z.subgroupOf (solvableResidual G)))
    (QuotientGroup.mk'_surjective (D.Z.subgroupOf (solvableResidual G)))

theorem simpleFactor_isSimpleSection : SimpleGroups.IsSimpleSection G D.simpleFactor :=
  D.power.simpleFactor_isSimpleSection (solvableResidual G)
    (QuotientGroup.mk' (D.Z.subgroupOf (solvableResidual G)))
    (QuotientGroup.mk'_surjective (D.Z.subgroupOf (solvableResidual G)))

end Data
end Feit.SolvableResidualChiefFactor
