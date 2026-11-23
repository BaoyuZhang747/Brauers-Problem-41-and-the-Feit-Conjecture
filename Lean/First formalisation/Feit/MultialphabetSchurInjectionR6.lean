import Feit.FinitePermutationOrbitInjectionR6
import Feit.ScalarOrbitSchurLabelsR6
import Feit.PartitionShapeLabelsR3

/-! The literal Schur basis vector of a zero-extended scalar-point label is
obtained by renaming the supported orbit alphabets. The exact point-label
comparison is the explicit premise of this generic lemma; actual common-
period consumers discharge it using same-psi norm transport. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.MultialphabetSchurInjectionR6
open MvPolynomial Function BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open FinitePermutationOrbitInjectionR6 PartitionShapeEquivalenceR3 ScalarOrbitSchurLabelsR6

variable {X Y : Type*} [Finite X] [Finite Y]
  (f : Equiv.Perm X) (g : Equiv.Perm Y) (j : X → Y)
  (hj : Injective j) (hs : Semiconj j f g)
local instance oldOrbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
local instance newOrbitFintype : Fintype (Orbits g) := Fintype.ofFinite _

variable (n N : ℕ) (i : MultialphabetSchurBasisR6.Index (orbitDegree f) n N)
  (i' : MultialphabetSchurBasisR6.Index (orbitDegree g) n N)
  (hpoints : points g (ofIndex g n N i')=
    FinitePointPartitionInjectionR6.push j (points f (ofIndex f n N i)))

include hpoints in
theorem diagram_at (o : Orbits f) : diagram (i'.2 (orbitMap f g j hj hs o))=diagram (i.2 o) := by
  induction o using Quotient.inductionOn with
  | h x =>
    have he := congrFun hpoints (j x)
    rw [FinitePointPartitionInjectionR6.push_apply j hj] at he
    change extend g (ofIndex g n N i') (Quotient.mk _ (j x))=
      extend f (ofIndex f n N i) (Quotient.mk _ x) at he
    rw [extend_ofIndex,extend_ofIndex] at he
    have hh := congrArg YoungDiagram.transpose he
    simpa only [YoungDiagram.transpose_transpose,orbitMap_mk] using hh

include hpoints in
theorem diagram_outside (o : Orbits g) (ho : o∉Set.range (orbitMap f g j hj hs)) :
    diagram (i'.2 o)=⊥ := by
  induction o using Quotient.inductionOn with
  | h y =>
    have hy : y∉Set.range j := by
      rintro ⟨x,rfl⟩
      exact ho ⟨Quotient.mk _ x,rfl⟩
    have he := congrFun hpoints y
    rw [FinitePointPartitionInjectionR6.push_of_not_mem_range j _ y hy] at he
    change extend g (ofIndex g n N i') (Quotient.mk _ y)=⊥ at he
    rw [extend_ofIndex] at he
    have hh := congrArg YoungDiagram.transpose he
    simpa only [YoungDiagram.transpose_transpose,show (⊥:YoungDiagram).transpose=⊥ from rfl] using hh

variable (R : Type*) [Field R]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)

include hpoints in
theorem basis_val :
    (MultialphabetSchurBasisR6.basis h hb ht R (orbitDegree g) n N (orbitDegree_pos g) i').val =
    rename (fun z : Orbits f × Fin n => (orbitMap f g j hj hs z.1,z.2))
      (MultialphabetSchurBasisR6.basis h hb ht R (orbitDegree f) n N (orbitDegree_pos f) i).val := by
  rw [MultialphabetSchurBasisR6.basis_val,MultialphabetSchurBasisR6.basis_val,map_prod]
  simp_rw [PartitionShapeLabelsR3.jacobiTrudi_eq_schur]
  symm
  apply Fintype.prod_of_injective (orbitMap f g j hj hs) (orbitMap_injective f g j hj hs)
  · intro o ho
    rw [diagram_outside f g j hj hs n N i i' hpoints o ho,
      MarkedSquareOrbitPolynomialR6.schur_bottom,map_one]
  · intro o
    rw [diagram_at f g j hj hs n N i i' hpoints o,rename_rename]
    rfl

end Feit.MultialphabetSchurInjectionR6
