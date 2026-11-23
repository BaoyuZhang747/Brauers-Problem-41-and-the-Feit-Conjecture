import Feit.MarkedSquareOrbitVectorsR6
import Feit.MarkedPermutationRigidityR6
import Feit.MultialphabetPermutationR6
import Feit.FiniteSchurOmegaAdamsR6

/-! A nontrivial weight-preserving permutation of the original labels has
zero Schur coefficient in the literal marked square-orbit fold. A nonzero
product coefficient forces the unchanged unmarked local Schur factors;
finite permutation rigidity then fixes every label. No local hook input or
ordinary character comparison is used for this vanishing result. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedSquareOrbitTwistR6
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open MarkedSquareOrbitVectorsR6 FiniteSchurTransposeR6
open PartitionShapeEquivalenceR3 YoungDiagramRemovableDominoR6
open MultialphabetNormalizedBaseChangeR3

variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
variable (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x)
  (Λ μ : YoungDiagram) (hdom : RemovableDomino Λ μ) (n : ℕ) (hn : rank f P hP≤n)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)

theorem targetIndex_labels (o : Orbits f) :
    labels (orbitDegree f) n (rank f P hP) (targetIndex f P hP n hn) o=
      (descend f P hP o).transpose := by
  change diagram ((allEquiv n (descend f P hP o).card
    ((degree_le_rank f P hP o).trans hn)).symm
    ⟨(descend f P hP o).transpose,card_transpose _⟩)=_
  exact congrArg Subtype.val ((allEquiv n (descend f P hP o).card
    ((degree_le_rank f P hP o).trans hn)).apply_symm_apply
    ⟨(descend f P hP o).transpose,card_transpose _⟩)

theorem unmarked_local (o : Orbits f) (ho : descend f P hP o≠Λ) :
    localVector f P hP Λ μ ℚ n hdom o =
      schurBasis h hb ht ℚ n _ ((targetIndex f P hP n hn).2 o) := by
  apply Subtype.ext
  rw [schurBasis_apply]
  change localPolynomial f P hP Λ μ ℚ n o =
    (FiniteSchurHomogeneityR3.schurVector ℚ n _ ((allEquiv n _
      ((degree_le_rank f P hP o).trans hn)).symm
      ⟨(descend f P hP o).transpose,card_transpose _⟩)).val
  rw [FiniteSchurOmegaAdamsR6.schurVector_partition_val]
  simp [localPolynomial,ho]

include hn in
theorem nonzero_unmarked
    (i : MultialphabetSchurBasisR6.Index (orbitDegree f) n (rank f P hP))
    (hi : (MultialphabetSchurBasisR6.basis h hb ht ℚ (orbitDegree f) n (rank f P hP)
      (orbitDegree_pos f)).repr (vector f P hP Λ μ ℚ n hdom) i≠0)
    (o : Orbits f) (ho : descend f P hP o≠Λ) :
    labels (orbitDegree f) n (rank f P hP) i o=(descend f P hP o).transpose := by
  by_cases hk : i.1=pattern f P hP
  · rcases i with ⟨k,i⟩
    dsimp only at hk
    subst k
    have he := MultialphabetSchurBasisR6.basis_repr_product h hb ht ℚ
      (orbitDegree f) n (rank f P hP) (orbitDegree_pos f) (pattern f P hP)
      (localVector f P hP Λ μ ℚ n hdom) i
    change _≠0 at hi
    rw [vector,he] at hi
    have hi₀ := (Finset.prod_ne_zero_iff.mp hi) o (Finset.mem_univ o)
    rw [unmarked_local f P hP Λ μ hdom n hn h hb ht o ho] at hi₀
    simp only [targetIndex,pattern] at hi₀
    rw [Module.Basis.repr_self] at hi₀
    have hs : i o=(targetIndex f P hP n hn).2 o := by
      by_contra hne
      exact hi₀ (Finsupp.single_eq_of_ne hne)
    change diagram (i o)=_
    rw [hs]
    exact targetIndex_labels f P hP n hn o
  · exact False.elim (hi (MultialphabetSchurBasisR6.basis_repr_product_off h hb ht ℚ
      (orbitDegree f) n (rank f P hP) (orbitDegree_pos f) (pattern f P hP)
      (localVector f P hP Λ μ ℚ n hdom) i hk))

theorem coefficient_eq_zero (e : Equiv.Perm (Orbits f))
    (he : ∀o,orbitDegree f (e o)=orbitDegree f o)
    (hne : (descend f P hP)∘e.symm≠descend f P hP) :
    (MultialphabetSchurBasisR6.basis h hb ht ℚ (orbitDegree f) n (rank f P hP)
      (orbitDegree_pos f)).repr (vector f P hP Λ μ ℚ n hdom)
      (MultialphabetPermutationR6.indexMap (orbitDegree f) n (rank f P hP) e he
        (targetIndex f P hP n hn))=0 := by
  by_contra hc
  apply hne
  funext o
  apply MarkedPermutationRigidityR6.labels_fixed_of_unmarked (descend f P hP) Λ e.symm
  intro x hx
  have hh := nonzero_unmarked f P hP Λ μ hdom n hn h hb ht _ hc x hx
  change diagram ((targetIndex f P hP n hn).2 (e.symm x))=(descend f P hP x).transpose at hh
  rw [show diagram ((targetIndex f P hP n hn).2 (e.symm x))=
    (descend f P hP (e.symm x)).transpose from targetIndex_labels f P hP n hn (e.symm x)] at hh
  have hh' := congrArg YoungDiagram.transpose hh
  simpa only [YoungDiagram.transpose_transpose] using hh'

end Feit.MarkedSquareOrbitTwistR6
