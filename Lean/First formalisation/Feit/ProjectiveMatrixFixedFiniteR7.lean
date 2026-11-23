import Feit.ProjectiveMatrixFrobeniusR7
import Feit.MatrixFrobeniusScalarTorusR6
import Feit.WeightCentralizerFixedDeterminantR7
import Feit.WeightCentralizerQFrobeniusR6
import Feit.FiniteFrobeniusFixedFieldR6
import Feit.AlgClosedScalarLangR3
import Feit.LangFixedTransporterR3

/-! Finiteness of the actual monomial coefficient/graph PGL fixed group.
A literal q-1 or q+1 scalar root corrects EVERY projectively fixed lift to
a fixed GL matrix. The GL fixed group embeds in matrices over the actual
finite q^m-fixed subfield, where m=2*orderOf(e). No Lang statement, finite
fixed-group premise or supplied projective action is used. -/

noncomputable section
open scoped Classical
namespace Feit.ProjectiveMatrixFixedFiniteR7
open Matrix MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3
open WeightCentralizerFrobeniusPowerR6 WeightCentralizerSemilinearR6
open WeightCentralizerFixedDeterminantR7 MatrixFrobeniusScalarTorusR6
open LangFixedTransporterR3 ProjectiveMatrixFrobeniusR7

variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

theorem reindex_scalar (e : Equiv.Perm I) (u : Lˣ) :
    reindex I L e (GeneralLinearGroup.scalar I u)=GeneralLinearGroup.scalar I u := by
  apply Units.ext
  ext i j
  change (Matrix.scalar I (u:L)) (e.symm i) (e.symm j)=(Matrix.scalar I (u:L)) i j
  simp only [Matrix.scalar_apply,Matrix.diagonal_apply,e.symm.injective.eq_iff]

theorem ambient_scalar (e : Equiv.Perm I) (b : Bool) (f : L ≃+* L) (u : Lˣ) :
    ambient I L e b f (GeneralLinearGroup.scalar I u)=
      GeneralLinearGroup.scalar I (scalarAction L b f u) := by
  cases b
  · change reindex I L e (coefficients f (GeneralLinearGroup.scalar I u))=_
    rw [coefficients_scalar,reindex_scalar]
    rfl
  · change reindex I L e (inverseTranspose (coefficients f (GeneralLinearGroup.scalar I u)))=_
    rw [coefficients_scalar,graph_scalar,reindex_scalar]
    rfl

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]

theorem scalarAction_q (b : Bool) (u : Lˣ) :
    scalarAction L b (qFrobeniusEquiv F L) u=
      if b then (u^(Nat.card F))⁻¹ else u^(Nat.card F) := by
  have h : Units.mapEquiv (qFrobeniusEquiv F L).toMulEquiv u=u^(Nat.card F) :=
    Units.ext (qFrobeniusEquiv_apply F L u.val)
  cases b
  · exact h
  · exact congrArg Inv.inv h

variable [IsAlgClosed L]

theorem scalar_lang_surjective (b : Bool) :
    Function.Surjective (fun u : Lˣ => u⁻¹*scalarAction L b (qFrobeniusEquiv F L) u) := by
  cases b
  · simpa only [scalarAction_q,Bool.false_eq_true,ite_false] using
      AlgClosedScalarLangR3.linearLang_surjective L (Nat.card F) (Finite.one_lt_card : 2≤Nat.card F)
  · simpa only [scalarAction_q,ite_true] using
      AlgClosedScalarLangR3.unitaryLang_surjective L (Nat.card F)

theorem exists_fixed_lift (e : Equiv.Perm I) (b : Bool) (x : ProjGenLinGroup I L)
    (hx : action I L e b (qFrobeniusEquiv F L) x=x) :
    ∃g : GeneralLinearGroup I L,
      ambient I L e b (qFrobeniusEquiv F L) g=g ∧ ProjGenLinGroup.mk g=x := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
  rw [action_mk] at hx
  obtain ⟨c,hc⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hx
  obtain ⟨a,ha⟩ := scalar_lang_surjective L F b c
  change a⁻¹*scalarAction L b (qFrobeniusEquiv F L) a=c at ha
  have ha' : scalarAction L b (qFrobeniusEquiv F L) a=c*a := by
    calc
      _=a*(a⁻¹*scalarAction L b (qFrobeniusEquiv F L) a) := by group
      _=a*c := by rw [ha]
      _=c*a := mul_comm _ _
  refine ⟨g*GeneralLinearGroup.scalar I a,?_,?_⟩
  · rw [map_mul,ambient_scalar,ha',map_mul,←mul_assoc,hc]
  · rw [map_mul,ProjGenLinGroup.mk_scalar,mul_one]

def fixedProjection (e : Equiv.Perm I) (b : Bool) :
    fixedSubgroup (ambient I L e b (qFrobeniusEquiv F L)) →*
      fixedSubgroup (action I L e b (qFrobeniusEquiv F L)) where
  toFun g := ⟨ProjGenLinGroup.mk g.val,by
    rw [mem_fixedSubgroup,action_mk]
    exact congrArg ProjGenLinGroup.mk g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

theorem fixedProjection_surjective (e : Equiv.Perm I) (b : Bool) :
    Function.Surjective (fixedProjection I L F e b) := by
  intro x
  obtain ⟨g,hg,hx⟩ := exists_fixed_lift I L F e b x.val x.property
  exact ⟨⟨g,hg⟩,Subtype.ext hx⟩

omit [IsAlgClosed L] in
theorem fixed_entries (e : Equiv.Perm I) (b : Bool)
    (g : fixedSubgroup (ambient I L e b (qFrobeniusEquiv F L))) (i j : I) :
    g.val.val i j ∈ FiniteFrobeniusFixedFieldR6.field F L (evenPeriod I e) := by
  have hp (m : ℕ) : ((ambient I L e b (qFrobeniusEquiv F L))^m) g.val=g.val := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',MulAut.mul_apply,ih]
      exact g.property
  have hh := hp (evenPeriod I e)
  rw [ambient_evenPeriod] at hh
  apply (FiniteFrobeniusFixedFieldR6.mem_field_iff F L _ _).mpr
  rw [←WeightCentralizerQFrobeniusR6.coefficient_power_entry I F L]
  exact congrArg (fun u : GeneralLinearGroup I L => u.val i j) hh

theorem generalLinear_fixed_finite (e : Equiv.Perm I) (b : Bool) :
    Finite (fixedSubgroup (ambient I L e b (qFrobeniusEquiv F L))) := by
  letI := FiniteFrobeniusFixedFieldR6.finite F L (evenPeriod I e) (evenPeriod_pos I e)
  let f : fixedSubgroup (ambient I L e b (qFrobeniusEquiv F L)) →
      Matrix I I (FiniteFrobeniusFixedFieldR6.field F L (evenPeriod I e)) :=
    fun g i j => ⟨g.val.val i j,fixed_entries I L F e b g i j⟩
  apply Finite.of_injective f
  intro g h hgh
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact congrArg (fun z : FiniteFrobeniusFixedFieldR6.field F L (evenPeriod I e) => (z:L))
    (congrFun (congrFun hgh i) j)

theorem projective_fixed_finite (e : Equiv.Perm I) (b : Bool) :
    Finite (fixedSubgroup (action I L e b (qFrobeniusEquiv F L))) := by
  letI := generalLinear_fixed_finite I L F e b
  exact Finite.of_surjective _ (fixedProjection_surjective I L F e b)

end Feit.ProjectiveMatrixFixedFiniteR7
