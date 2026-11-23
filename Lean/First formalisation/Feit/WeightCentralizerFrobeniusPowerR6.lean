import Feit.WeightCentralizerGraphSemilinearR6
import Feit.MatrixPrimeFrobeniusR6
import Mathlib.GroupTheory.OrderOfElement

/-! The actual equality-weight centralizer is preserved by permutation,
coefficient and optional inverse-transpose automorphisms. A concrete positive
even power removes the permutation and graph factors. No Lang surjectivity,
connectedness or abstract Levi predicate is assumed. -/

noncomputable section
namespace Feit.WeightCentralizerFrobeniusPowerR6
open Matrix MatrixGraphFrobeniusR3 GeneralLinearWeightCentralizerR6
open WeightCentralizerSemilinearR6

variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

def reindexHom : Equiv.Perm I →* MulAut (GeneralLinearGroup I L) where
  toFun := reindex I L
  map_one' := by
    apply MulEquiv.ext
    intro g
    apply Units.ext
    rfl
  map_mul' e f := by
    apply MulEquiv.ext
    intro g
    apply Units.ext
    rfl

theorem reindex_coefficients_commute (e : Equiv.Perm I) (f : L ≃+* L) :
    Commute (reindex I L e) (coefficients f) := by
  apply MulEquiv.ext
  intro g
  apply Units.ext
  rfl

theorem reindex_graph_commute (e : Equiv.Perm I) :
    Commute (reindex I L e) (inverseTranspose (I:=I) (K:=L)) := by
  apply MulEquiv.ext
  intro g
  apply Units.ext
  rfl

theorem graph_coefficients_commute (f : L ≃+* L) :
    Commute (inverseTranspose (I:=I) (K:=L)) (coefficients f) := by
  apply MulEquiv.ext
  intro g
  apply Units.ext
  rfl

def optionalGraph (b : Bool) : MulAut (GeneralLinearGroup I L) :=
  if b then inverseTranspose else 1

def ambient (e : Equiv.Perm I) (b : Bool) (f : L ≃+* L) :
    MulAut (GeneralLinearGroup I L) :=
  reindex I L e * optionalGraph I L b * coefficients f

theorem ambient_false (e : Equiv.Perm I) (f : L ≃+* L)
    (g : GeneralLinearGroup I L) :
    ambient I L e false f g = reindex I L e (coefficients f g) := rfl

theorem ambient_true (e : Equiv.Perm I) (f : L ≃+* L)
    (g : GeneralLinearGroup I L) :
    ambient I L e true f g = GeneralLinearCorrectedGraphR6.corrected I L e
      (GeneralLinearGroup.map f.toRingHom g) := rfl

theorem ambient_mem (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (b : Bool) (f : L ≃+* L) (g : GeneralLinearGroup I L) :
    ambient I L e b f g ∈ centralizer I w L ↔ g ∈ centralizer I w L := by
  cases b
  · exact semilinear_mem I w L e he f g
  · exact WeightCentralizerGraphSemilinearR6.graph_semilinear_mem I w L e he f g

def evenPeriod (e : Equiv.Perm I) : ℕ := 2 * orderOf e

omit [DecidableEq I] in
theorem evenPeriod_pos (e : Equiv.Perm I) : 0 < evenPeriod I e :=
  Nat.mul_pos (by decide) (orderOf_pos e)

omit [Fintype I] [DecidableEq I] in
theorem evenPeriod_even (e : Equiv.Perm I) : Even (evenPeriod I e) := by
  exact ⟨orderOf e, by simp [evenPeriod, two_mul]⟩

theorem reindex_evenPeriod (e : Equiv.Perm I) :
    (reindex I L e)^(evenPeriod I e)=1 := by
  change (reindexHom I L e)^(evenPeriod I e)=1
  rw [← map_pow]
  have hp : e^(evenPeriod I e)=1 := by
    rw [evenPeriod, mul_comm 2, pow_mul, pow_orderOf_eq_one, one_pow]
  rw [hp, map_one]

theorem optionalGraph_evenPeriod (e : Equiv.Perm I) (b : Bool) :
    (optionalGraph I L b)^(evenPeriod I e)=1 := by
  cases b
  · exact one_pow _
  · change (inverseTranspose (I:=I) (K:=L))^(2 * orderOf e)=1
    rw [pow_mul, MatrixPrimeFrobeniusR6.graph_square I L, one_pow]

theorem ambient_evenPeriod (e : Equiv.Perm I) (b : Bool) (f : L ≃+* L) :
    (ambient I L e b f)^(evenPeriod I e) =
      (coefficients (I:=I) f)^(evenPeriod I e) := by
  have hrg : Commute (reindex I L e) (optionalGraph I L b) := by
    cases b
    · exact Commute.one_right _
    · exact reindex_graph_commute I L e
  have hgc : Commute (optionalGraph I L b) (coefficients (I:=I) f) := by
    cases b
    · exact Commute.one_left _
    · exact graph_coefficients_commute I L f
  rw [ambient, ((reindex_coefficients_commute I L e f).mul_left hgc).mul_pow,
    hrg.mul_pow, reindex_evenPeriod, optionalGraph_evenPeriod, one_mul, one_mul]

def action (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (b : Bool) (f : L ≃+* L) : MulAut (centralizer I w L) where
  toFun g := ⟨ambient I L e b f g.val, (ambient_mem I L w e he b f g.val).mpr g.property⟩
  invFun g := ⟨(ambient I L e b f).symm g.val, by
    apply (ambient_mem I L w e he b f _).mp
    simpa only [MulEquiv.apply_symm_apply] using g.property⟩
  left_inv g := Subtype.ext ((ambient I L e b f).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((ambient I L e b f).apply_symm_apply g.val)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

theorem action_val (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (b : Bool) (f : L ≃+* L) (g : centralizer I w L) :
    (action I L w e he b f g).val=ambient I L e b f g.val := rfl

theorem action_pow_val (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (b : Bool) (f : L ≃+* L) (m : ℕ) (g : centralizer I w L) :
    (((action I L w e he b f)^m) g).val=((ambient I L e b f)^m) g.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ']
    change ambient I L e b f ((((action I L w e he b f)^m) g).val) =
      ambient I L e b f (((ambient I L e b f)^m) g.val)
    rw [ih]

def coefficientAction (w : I → ℤ) (f : L ≃+* L) : MulAut (centralizer I w L) :=
  action I L w 1 (fun _ _ => Iff.rfl) false f

theorem coefficientAction_val (w : I → ℤ) (f : L ≃+* L)
    (g : centralizer I w L) :
    (coefficientAction I L w f g).val=coefficients f g.val := rfl

theorem coefficientAction_pow_val (w : I → ℤ) (f : L ≃+* L)
    (m : ℕ) (g : centralizer I w L) :
    (((coefficientAction I L w f)^m) g).val=((coefficients (I:=I) f)^m) g.val := by
  have ha : ambient I L 1 false f=coefficients (I:=I) f := by
    apply MulEquiv.ext
    intro x
    rfl
  exact (action_pow_val I L w 1 (fun _ _ => Iff.rfl) false f m g).trans
    (congrArg (fun a : MulAut (GeneralLinearGroup I L) => (a^m) g.val) ha)

theorem action_evenPeriod (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (b : Bool) (f : L ≃+* L) :
    (action I L w e he b f)^(evenPeriod I e)=
      (coefficientAction I L w f)^(evenPeriod I e) := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  rw [action_pow_val, coefficientAction_pow_val, ambient_evenPeriod]

end Feit.WeightCentralizerFrobeniusPowerR6
