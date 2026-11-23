import Feit.WeightCentralizerFrobeniusPowerR6
import Feit.MatrixPermutationConjugationR3

/-! Actual permutation-matrix transport from monomial e-Frobenius to
inverse-e-Frobenius. The permutation and its two finite combinatorial
properties are explicit here; existence is a separate finite proof.
Block preservation holds over EVERY commutative algebra, not just its
rational points. No duality, character or Levi theorem is assumed. -/

noncomputable section
namespace Feit.BlockReversalMatrixTransportR7
open Matrix MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3
open GeneralLinearWeightCentralizerR6 WeightCentralizerSemilinearR6
open WeightCentralizerFrobeniusPowerR6

variable (I : Type*) [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem permutation_intertwines (e r : Equiv.Perm I)
    (hr : r*e*r⁻¹=e⁻¹) : r*e=e⁻¹*r := by
  have h := congrArg (fun x : Equiv.Perm I => x*r) hr
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using h

section Ring
variable (A : Type*) [CommRing A]

theorem reindex_conjugation (r : Equiv.Perm I) (g : GeneralLinearGroup I A) :
    reindex I A r g=permutationUnit A r*g*(permutationUnit A r)⁻¹ :=
  reindex_units_eq_conjugation A r g

theorem conjugation_preserves_block (w : I → ℤ) (r : Equiv.Perm I)
    (hw : ∀ i j,w (r i)=w (r j) ↔ w i=w j) (g : GeneralLinearGroup I A) :
    permutationUnit A r*g*(permutationUnit A r)⁻¹∈centralizer I w A ↔
      g∈centralizer I w A := by
  rw [←reindex_conjugation]
  exact reindex_mem I w A r hw g

theorem reindex_determinant (r : Equiv.Perm I) (g : GeneralLinearGroup I A) :
    GeneralLinearGroup.det (reindex I A r g)=GeneralLinearGroup.det g := by
  rw [reindex_conjugation,map_mul,map_mul,map_inv]
  simp [mul_comm,mul_assoc]

theorem reindex_naturality (B : Type*) [CommRing B] (f : A →+* B)
    (r : Equiv.Perm I) (g : GeneralLinearGroup I A) :
    GeneralLinearGroup.map f (reindex I A r g)=
      reindex I B r (GeneralLinearGroup.map f g) := by
  apply Units.ext
  rfl

end Ring

section Field
variable (L : Type*) [Field L] (e r : Equiv.Perm I)
  (hr : r*e*r⁻¹=e⁻¹) (b : Bool) (f : L ≃+* L)

include hr in
theorem reindex_intertwines :
    reindex I L r*reindex I L e=reindex I L e⁻¹*reindex I L r := by
  change reindexHom I L r*reindexHom I L e=
    reindexHom I L e⁻¹*reindexHom I L r
  rw [←map_mul,←map_mul,permutation_intertwines I e r hr]

theorem optionalGraph_commute :
    Commute (reindex I L r) (optionalGraph I L b) := by
  cases b
  · exact Commute.one_right _
  · exact reindex_graph_commute I L r

include hr in
theorem ambient_intertwines :
    reindex I L r*ambient I L e b f=ambient I L e⁻¹ b f*reindex I L r := by
  have hrg := (optionalGraph_commute I L r b).eq
  have hrc := (reindex_coefficients_commute I L r f).eq
  unfold ambient
  calc
    _=(reindex I L r*reindex I L e)*optionalGraph I L b*coefficients f := by group
    _=(reindex I L e⁻¹*reindex I L r)*optionalGraph I L b*coefficients f := by
      rw [reindex_intertwines I L e r hr]
    _=reindex I L e⁻¹*(reindex I L r*optionalGraph I L b)*coefficients f := by group
    _=reindex I L e⁻¹*(optionalGraph I L b*reindex I L r)*coefficients f := by rw [hrg]
    _=reindex I L e⁻¹*optionalGraph I L b*(reindex I L r*coefficients f) := by group
    _=reindex I L e⁻¹*optionalGraph I L b*(coefficients f*reindex I L r) := by rw [hrc]
    _=_ := by group

include hr in
theorem ambient_square (g : GeneralLinearGroup I L) :
    reindex I L r (ambient I L e b f g)=
      ambient I L e⁻¹ b f (reindex I L r g) :=
  congrArg (fun a : MulAut (GeneralLinearGroup I L) => a g)
    (ambient_intertwines I L e r hr b f)

include hr in
theorem fixed_iff (g : GeneralLinearGroup I L) :
    ambient I L e⁻¹ b f (reindex I L r g)=reindex I L r g ↔
      ambient I L e b f g=g := by
  rw [←ambient_square I L e r hr b f]
  exact (reindex I L r).injective.eq_iff

end Field
end Feit.BlockReversalMatrixTransportR7
