import Feit.TypeADiagonalTorusRepresentationR8

/-! Actual projective diagonal parameters attached to the native type-A
character lattice. A constant vector becomes one common scalar, and the
opposite-lattice evaluation is the literal integer pairing. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProjectiveParametersR9
open TypeADiagonalLatticesR8 TypeADiagonalTorusRepresentationR8
variable (I : Type*) [Fintype I] [DecidableEq I]
variable (T : Type*) [CommGroup T] (t : T)

def coordinateParameter : (I→ℤ)→+Additive (ProjectiveDiagonal I T) where
  toFun a := Additive.ofMul (QuotientGroup.mk' (commonScalar I T).range (fun i=>t^a i))
  map_zero' := by
    change QuotientGroup.mk' (commonScalar I T).range (fun _ : I=>t^(0:ℤ))=1
    simp only [zpow_zero]
    exact map_one (QuotientGroup.mk' (commonScalar I T).range)
  map_add' a b := by
    change QuotientGroup.mk' (commonScalar I T).range (fun i=>t^(a i+b i))=
      QuotientGroup.mk' (commonScalar I T).range (fun i=>t^a i)*
        QuotientGroup.mk' (commonScalar I T).range (fun i=>t^b i)
    rw [←map_mul]
    congr 1
    funext i
    exact zpow_add t (a i) (b i)

def parameter : Character I→+Additive (ProjectiveDiagonal I T) :=
  QuotientAddGroup.lift _ (coordinateParameter I T t) (by
    rintro _ ⟨c,rfl⟩
    change QuotientGroup.mk' (commonScalar I T).range (fun _ : I=>t^c)=1
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨t^c,rfl⟩)

@[simp] theorem parameter_class (a : I→ℤ) :
    Additive.toMul (parameter I T t (classOf I a))=
      QuotientGroup.mk' (commonScalar I T).range (fun i=>t^a i) := rfl

theorem parameter_evaluation (x : Character I) (y : Cocharacter I) :
    Additive.toMul ((projectiveEvaluation I T
      (Additive.toMul (parameter I T t x))).toAdd y)=t^(pairing I x y) := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (constant I).range x
  change (∏i,(t^a i)^y.val i)=t^(∑i,a i*y.val i)
  simp only [←zpow_mul]
  have hs (s : Finset I) : (∏i∈s,t^(a i*y.val i))=t^(∑i∈s,a i*y.val i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [hi,ih,zpow_add]
  exact hs Finset.univ

theorem parameter_zsmul (z : ℤ) (x : Character I) :
    Additive.toMul (parameter I T t (z • x))=
      Additive.toMul (parameter I T t x)^z := by
  rw [map_zsmul]
  rfl

end Feit.TypeAProjectiveParametersR9
