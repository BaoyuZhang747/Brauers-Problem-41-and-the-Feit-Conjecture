import Feit.ClassicalBlockInnerGeometryR7
import Feit.ProjectiveMatrixFrobeniusR7
import Feit.WeightCentralizerActionPowersR7
import Feit.WeightCentralizerFixedDeterminantR7

/-! Actual paired monomial actions. Commuting literal index permutations
and coefficient maps give full GL Frobenius commutation on both primal and
inverse-permutation dual sides. The finite actions are derived restrictions;
no supplied finite action or DL input is used. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ClassicalBlockMonomialActionR7
open Matrix MatrixGraphFrobeniusR3 GeneralLinearWeightCentralizerR6
open WeightCentralizerSemilinearR6 WeightCentralizerFrobeniusPowerR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalBlockInnerGeometryR7 LangFixedTransporterR3

variable (I : Type*) (L : Type) [Fintype I] [DecidableEq I] [Field L]

theorem ambient_commute (e w : Equiv.Perm I) (hew : Commute w e)
    (a b : Bool) (f q : L ≃+* L) (hfq : Commute f q) :
    Commute (ambient I L w b f) (ambient I L e a q) := by
  have hrr : Commute (reindex I L w) (reindex I L e) := by
    change reindexHom I L w * reindexHom I L e = reindexHom I L e * reindexHom I L w
    rw [←map_mul,←map_mul,hew.eq]
  have hrg (v : Equiv.Perm I) (c : Bool) : Commute (reindex I L v) (optionalGraph I L c) := by
    cases c
    · exact Commute.one_right _
    · exact reindex_graph_commute I L v
  have hgc (c : Bool) (s : L ≃+* L) : Commute (optionalGraph I L c) (coefficients (I:=I) s) := by
    cases c
    · exact Commute.one_left _
    · exact graph_coefficients_commute I L s
  have hgg : Commute (optionalGraph I L b) (optionalGraph I L a) := by
    cases b <;> cases a
    · exact Commute.refl _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact Commute.refl _
  have hcc : Commute (coefficients (I:=I) f) (coefficients q) := by
    change WeightCentralizerActionPowersR7.coefficientsHom I L f *
      WeightCentralizerActionPowersR7.coefficientsHom I L q =
      WeightCentralizerActionPowersR7.coefficientsHom I L q *
      WeightCentralizerActionPowersR7.coefficientsHom I L f
    rw [←map_mul,←map_mul,hfq.eq]
  exact (((hrr.mul_right (hrg w a)).mul_right (reindex_coefficients_commute I L w q)).mul_left
    (((hrg e b).symm.mul_right hgg).mul_right (hgc b q))).mul_left
      ((((reindex_coefficients_commute I L e f).symm.mul_right (hgc a f).symm).mul_right hcc))

theorem ambient_det (e : Equiv.Perm I) (b : Bool) (f : L ≃+* L)
    (g : GeneralLinearGroup I L) :
    GeneralLinearGroup.det (ambient I L e b f g)=
      WeightCentralizerFixedDeterminantR7.scalarAction L b f (GeneralLinearGroup.det g) := by
  cases b
  · change GeneralLinearGroup.det (reindex I L e (coefficients f g))=_
    rw [WeightCentralizerFixedDeterminantR7.reindex_det,StandardMatrixFixedDeterminantR6.coefficients_det]
    rfl
  · change GeneralLinearGroup.det (reindex I L e (inverseTranspose (coefficients f g)))=_
    rw [WeightCentralizerFixedDeterminantR7.reindex_det,StandardMatrixFixedDeterminantR6.inverseTranspose_det,
      StandardMatrixFixedDeterminantR6.coefficients_det]
    rfl

theorem ambient_det_one_iff (e : Equiv.Perm I) (b : Bool) (f : L ≃+* L)
    (g : GeneralLinearGroup I L) :
    GeneralLinearGroup.det (ambient I L e b f g)=1 ↔GeneralLinearGroup.det g=1 := by
  rw [ambient_det]
  exact (WeightCentralizerFixedDeterminantR7.scalarAction L b f).map_eq_one_iff

omit [Fintype I] [DecidableEq I] [Field L] in
private theorem fixed_stable {G : Type*} [Group G] (A F : MulAut G) (h : Commute A F) (g : G) :
    g∈fixedSubgroup F ↔A g∈fixedSubgroup F := by
  change F g=g ↔F (A g)=A g
  have he : A (F g)=F (A g) := congrArg (fun t : MulAut G => t g) h.eq
  rw [←he]
  exact A.injective.eq_iff.symm

variable (F : Type) [Field F] [Finite F] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem coefficient_q_commute (f : L ≃+* L) : Commute f (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) := by
  apply RingEquiv.ext
  intro z
  change f (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L z)=
    FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L (f z)
  rw [FiniteFieldFixedMatricesR3.qFrobeniusEquiv_apply,FiniteFieldFixedMatricesR3.qFrobeniusEquiv_apply,map_pow]

variable (p : ℕ) (D : BlockDatum F L) (w : Equiv.Perm (Fin D.n))
  (hw : ∀i j,D.weight (w i)=D.weight (w j) ↔D.weight i=D.weight j)
  (hcomm : Commute w D.permutation) (b : Bool) (f : L ≃+* L)
  (k : ℕ) (hf : ∀z:L,f z=z^(p^k))

include hw hcomm in
private theorem primal_stable (lower : Bool) (g : MatrixGL L D.n) :
    g∈rationalGroup F L D lower ↔ambient (Fin D.n) L w b f g∈rationalGroup F L D lower := by
  have hc := ambient_commute (Fin D.n) L D.permutation w hcomm D.graph b f
    (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) (coefficient_q_commute L F f)
  have hp : g∈primal F L D.toFrobeniusDatum ↔ambient (Fin D.n) L w b f g∈primal F L D.toFrobeniusDatum :=
    and_congr (ambient_det_one_iff (Fin D.n) L w b f g).symm (fixed_stable _ _ hc g)
  cases lower
  · exact hp
  · exact and_congr hp (ambient_mem (Fin D.n) L D.weight w hw b f g).symm

include hcomm in
private theorem dual_commutes :
    Commute (ProjectiveMatrixFrobeniusR7.action (Fin D.n) L w.symm b f) D.projective := by
  have hc := ambient_commute (Fin D.n) L D.permutation.symm w.symm hcomm.inv_inv D.graph b f
    (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) (coefficient_q_commute L F f)
  apply MulEquiv.ext
  intro x
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
  change ProjectiveMatrixFrobeniusR7.action (Fin D.n) L w.symm b f (D.projective (ProjGenLinGroup.mk g))=
    D.projective (ProjectiveMatrixFrobeniusR7.action (Fin D.n) L w.symm b f (ProjGenLinGroup.mk g))
  rw [D.projective_square,ProjectiveMatrixFrobeniusR7.action_mk,
    ProjectiveMatrixFrobeniusR7.action_mk,D.projective_square]
  exact congrArg ProjGenLinGroup.mk (congrArg (fun t : MulAut (MatrixGL L D.n) => t g) hc.eq)

include hw hcomm in
private theorem dual_stable (lower : Bool) (g : PGL L D.n) :
    g∈rationalDual F L D lower ↔
      ProjectiveMatrixFrobeniusR7.action (Fin D.n) L w.symm b f g∈rationalDual F L D lower := by
  have hp := fixed_stable _ _ (dual_commutes L F D w hcomm b f) g
  have hwi : ∀i j,D.weight (w.symm i)=D.weight (w.symm j) ↔D.weight i=D.weight j := by
    intro i j
    simpa only [Equiv.apply_symm_apply] using (hw (w.symm i) (w.symm j)).symm
  have hb := image_stable ProjGenLinGroup.mk (centralizer (Fin D.n) D.weight L)
    (ambient (Fin D.n) L w.symm b f) (ProjectiveMatrixFrobeniusR7.action (Fin D.n) L w.symm b f)
    (fun y => (ambient_mem (Fin D.n) L D.weight w.symm hwi b f y).symm)
    (ProjectiveMatrixFrobeniusR7.action_mk (Fin D.n) L w.symm b f) g
  cases lower
  · exact hp
  · exact and_congr hp hb

def pairedAction : PairedBlockAction F L p D where
  exponent := k
  coefficient := f
  powerEquation := hf
  permutation := w
  fibers := hw
  graph := b
  primalInner := 1
  dualInner := 1
  primalInner_mem := (centralizer (Fin D.n) D.weight L).one_mem
  dualInner_mem := (centralizer (Fin D.n) D.weight L).one_mem
  primal_commutes := by
    change Commute (MulAut.conj 1 * ambient (Fin D.n) L w b f) _
    rw [map_one,one_mul]
    exact ambient_commute (Fin D.n) L D.permutation w hcomm D.graph b f
      (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) (coefficient_q_commute L F f)
  dual_commutes := by
    change Commute (MulAut.conj 1 * ambient (Fin D.n) L w.symm b f) _
    rw [map_one,one_mul]
    exact ambient_commute (Fin D.n) L D.permutation.symm w.symm hcomm.inv_inv D.graph b f
      (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) (coefficient_q_commute L F f)
  primalAction lower := InductionEquivariance.restrictAut (rationalGroup F L D lower)
    (ambient (Fin D.n) L w b f) (primal_stable L F D w hw hcomm b f lower)
  primal_square lower g := by
    change _=MulAut.conj 1 (ambient (Fin D.n) L w b f g.val)
    simp
  dualAction lower := InductionEquivariance.restrictAut (rationalDual F L D lower)
    (ProjectiveMatrixFrobeniusR7.action (Fin D.n) L w.symm b f) (dual_stable L F D w hw hcomm b f lower)
  dual_square lower g x hx := by
    change ProjectiveMatrixFrobeniusR7.action (Fin D.n) L w.symm b f g.val=
      ProjGenLinGroup.mk (MulAut.conj 1 (ambient (Fin D.n) L w.symm b f x))
    rw [map_one]
    change ProjectiveMatrixFrobeniusR7.action (Fin D.n) L w.symm b f g.val=
      ProjGenLinGroup.mk (ambient (Fin D.n) L w.symm b f x)
    rw [←hx,ProjectiveMatrixFrobeniusR7.action_mk]

theorem primal_square (lower : Bool) (g : rationalGroup F L D lower) :
    ((pairedAction L F p D w hw hcomm b f k hf).primalAction lower g).val=
      ambient (Fin D.n) L w b f g.val := rfl

theorem dual_square (lower : Bool) (g : rationalDual F L D lower) :
    ((pairedAction L F p D w hw hcomm b f k hf).dualAction lower g).val=
      ProjectiveMatrixFrobeniusR7.action (Fin D.n) L w.symm b f g.val := rfl

end Feit.ClassicalBlockMonomialActionR7
