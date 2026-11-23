import Feit.FinitePointPartitionLabelsR6
import Feit.MultialphabetIndexRestrictionR6
import Feit.MarkedSquareOrbitTwistR6

/-! Every genuine weighted Schur index on the full scalar orbit quotient
defines an actual bounded scalar label of the original rank. The usual
character partition is the transpose of its Schur diagram. Large-period
orbits are empty by the weighted budget, and the actual label assignment
is injective. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarOrbitSchurLabelsR6
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open MultialphabetNormalizedBaseChangeR3 MultialphabetIndexRestrictionR6
open PartitionShapeEquivalenceR3

variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
local instance boundedFinite (N : ℕ) : Finite (BoundedOrbits f N) :=
  Finite.of_injective Subtype.val Subtype.val_injective
local instance boundedFintype (N : ℕ) : Fintype (BoundedOrbits f N) := Fintype.ofFinite _

theorem off_bound (N : ℕ) (o : Orbits f)
    (ho : o ∉ Set.range (Subtype.val : BoundedOrbits f N → Orbits f)) :
    N<orbitDegree f o := by
  by_contra hh
  exact ho ⟨⟨o,orbitDegree_pos f o,by omega⟩,rfl⟩

def ofIndex (n N : ℕ) (i : MultialphabetSchurBasisR6.Index (orbitDegree f) n N) :
    Labels f N := by
  let j : BoundedOrbits f N → Orbits f := Subtype.val
  let ri := restrictIndex (orbitDegree f) n N j Subtype.val_injective (off_bound f N) i
  refine ⟨fun o => (diagram (ri.2 o)).transpose,?_⟩
  simpa only [card_transpose,diagram_card,Function.comp_apply,j,degree] using ri.1.property

theorem ofIndex_apply (n N : ℕ) (i : MultialphabetSchurBasisR6.Index (orbitDegree f) n N)
    (o : BoundedOrbits f N) :
    (ofIndex f n N i).val o=(diagram (i.2 o.val)).transpose := rfl

theorem extend_ofIndex (n N : ℕ) (i : MultialphabetSchurBasisR6.Index (orbitDegree f) n N)
    (o : Orbits f) : extend f (ofIndex f n N i) o=(diagram (i.2 o)).transpose := by
  by_cases ho : 0<orbitDegree f o ∧ orbitDegree f o≤N
  · exact (extend_apply f (ofIndex f n N i) ⟨o,ho⟩).trans (ofIndex_apply f n N i ⟨o,ho⟩)
  · have hh : N<orbitDegree f o := by
      have hp := orbitDegree_pos f o
      omega
    have he := labels_zero_of_large_weight (orbitDegree f) n N i o hh
    change diagram (i.2 o)=⊥ at he
    rw [extend,dif_neg ho,he]
    ext x
    simp

theorem ofIndex_injective (n N : ℕ) : Function.Injective (ofIndex f n N) := by
  intro i j he
  apply labels_injective (orbitDegree f) n N
  funext o
  have hv := congrArg (fun z => extend f z o) he
  rw [extend_ofIndex,extend_ofIndex] at hv
  have hh := congrArg YoungDiagram.transpose hv
  simpa only [YoungDiagram.transpose_transpose,MultialphabetNormalizedBaseChangeR3.labels] using hh

theorem ofIndex_target (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x)
    (n : ℕ) (hn : MarkedSquareOrbitVectorsR6.rank f P hP≤n)
    (o : BoundedOrbits f (MarkedSquareOrbitVectorsR6.rank f P hP)) :
    (ofIndex f n (MarkedSquareOrbitVectorsR6.rank f P hP)
      (MarkedSquareOrbitVectorsR6.targetIndex f P hP n hn)).val o =
        descend f P hP o.val := by
  rw [ofIndex_apply]
  have he := MarkedSquareOrbitTwistR6.targetIndex_labels f P hP n hn o.val
  change diagram ((MarkedSquareOrbitVectorsR6.targetIndex f P hP n hn).2 o.val)=_ at he
  rw [he,YoungDiagram.transpose_transpose]

end Feit.ScalarOrbitSchurLabelsR6
