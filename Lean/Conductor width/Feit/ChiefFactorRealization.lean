import Feit.ChiefFactorStructure
import Feit.SimpleGroups

/-!
# Concrete consequences of the standard chief-factor structure input

The direct-power isomorphism comes only from the explicitly named finite
characteristically-simple structure input. The actual coordinate action,
its transitivity, and the quotient of an actual normal subgroup yielding a
simple factor are then constructed. The last witness is stronger than an
arbitrary simple section: its numerator is normal in the original group.
No assertion equating arbitrary simple sections with composition factors is made.
-/

noncomputable section
namespace Feit.ChiefFactorStructure

universe u

variable {G Q : Type u} [Group G] [Group Q]

/-- Apply only the named standard structure theorem after proving its
characteristic-simplicity hypothesis from ambient minimality. -/
theorem exists_simplePower_of_actionSimple [Finite Q] [Nontrivial Q]
    (hstructure : FiniteCharacteristicallySimpleInput.{u})
    (a : G →* MulAut Q) (hmin : IsActionSimple a) : Nonempty (SimplePower Q) :=
  hstructure Q (characteristicallySimple_of_actionSimple a hmin)

namespace SimplePower

variable (D : SimplePower Q)

/-- The actual ambient action transported through the direct-power isomorphism. -/
def coordinateAction (a : G →* MulAut Q) : G →* MulAut (Fin D.d → D.S) :=
  (MulAut.congr D.equiv).toMonoidHom.comp a

@[simp] theorem coordinateAction_apply (a : G →* MulAut Q) (g : G) (x : Q) :
    D.coordinateAction a g (D.equiv x) = D.equiv (a g x) := by
  simp [coordinateAction]

/-- The actual permutation action on the simple direct factors. -/
def coordinatePermutation [Group.IsPerfect Q] (a : G →* MulAut Q) :
    G →* Equiv.Perm (Fin D.d) :=
  (SimpleProductAutomorphisms.permutationHom D.factor_nonabelian).comp
    (D.coordinateAction a)

theorem coordinatePermutation_transitive [Group.IsPerfect Q]
    (a : G →* MulAut Q) (hmin : IsActionSimple a) (i j : Fin D.d) :
    ∃ g : G, D.coordinatePermutation a g i = j :=
  coordinate_transitive D.factor_nonabelian (D.coordinateAction a)
    (isActionSimple_congr a D.equiv hmin) i j

/-- The finite nonabelian simple group used by the later source condition. -/
def simpleFactor [Group.IsPerfect Q] : NonabelianFiniteSimpleGroup.{u} where
  Carrier := D.S
  group := inferInstance
  finite := inferInstance
  simple := inferInstance
  nonabelian := D.factor_nonabelian

/-- The actual map from a section numerator to one of its simple factors. -/
def numeratorFactorMap (R : Subgroup G) (q : R →* Q) (i : Fin D.d) : R →* D.S :=
  (D.factorMap i).comp q

theorem numeratorFactorMap_surjective (R : Subgroup G) (q : R →* Q)
    (hq : Function.Surjective q) (i : Fin D.d) :
    Function.Surjective (D.numeratorFactorMap R q i) :=
  (D.factorMap_surjective i).comp hq

/-- The literal quotient yielding the simple factor, with its actual kernel. -/
def factorQuotientEquiv (R : Subgroup G) (q : R →* Q)
    (hq : Function.Surjective q) (i : Fin D.d) :
    R ⧸ (D.numeratorFactorMap R q i).ker ≃* D.S :=
  QuotientGroup.quotientKerEquivOfSurjective (D.numeratorFactorMap R q i)
    (D.numeratorFactorMap_surjective R q hq i)

/-- A concrete simple factor in a subnormal chain: `K` is normal in the
actual normal subgroup `R`, and its quotient is the prescribed simple group.
For finite groups this is the standard composition-factor witness, obtained
by refining the chain through `K` and `R`. -/
theorem normal_simple_factor_witness [Group.IsPerfect Q]
    (R : Subgroup G) [R.Normal] (q : R →* Q) (hq : Function.Surjective q) :
    ∃ H : Subgroup G, H.Normal ∧
      ∃ K : Subgroup H, ∃ _ : K.Normal, Nonempty (H ⧸ K ≃* D.simpleFactor.Carrier) := by
  let i : Fin D.d := ⟨0, D.positive⟩
  exact ⟨R, inferInstance, (D.numeratorFactorMap R q i).ker, inferInstance,
    ⟨D.factorQuotientEquiv R q hq i⟩⟩

/-- The weaker simple-section interface follows, without identifying that
general interface with composition factors. -/
theorem simpleFactor_isSimpleSection [Group.IsPerfect Q]
    (R : Subgroup G) (q : R →* Q) (hq : Function.Surjective q) :
    SimpleGroups.IsSimpleSection G D.simpleFactor :=
  ⟨R, D.numeratorFactorMap R q ⟨0, D.positive⟩,
    D.numeratorFactorMap_surjective R q hq ⟨0, D.positive⟩⟩

end SimplePower
end Feit.ChiefFactorStructure
