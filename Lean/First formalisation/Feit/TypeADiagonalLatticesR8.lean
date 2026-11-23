import Feit.TorusLatticeEvaluationR7
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Pi

/-! The actual type-A diagonal lattices: X(SL)=Z^I/Z*1 and
Y(SL)=ker(sum), with their coordinate pairing. The PGL lattices are the
opposite pair. The pairing is a perfect integer pairing, and evaluation
on determinant-one diagonal tuples is the literal monomial. No product
series, algebraic root-datum recognition or published input is assumed. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.TypeADiagonalLatticesR8
variable (I : Type*) [Fintype I] [DecidableEq I]

def constant : ℤ →+ (I → ℤ) where
  toFun c := fun _=>c
  map_zero' := rfl
  map_add' _ _ := rfl

def total : (I → ℤ) →+ ℤ where
  toFun a := ∑i,a i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

abbrev Character := (I → ℤ) ⧸ (constant I).range
abbrev Cocharacter := (total I).ker
abbrev ProjectiveCharacter := Cocharacter I
abbrev ProjectiveCocharacter := Character I

def classOf : (I → ℤ) →+ Character I := QuotientAddGroup.mk' (constant I).range

def coordinatePair : (I → ℤ) →+ (Cocharacter I →+ ℤ) where
  toFun a :=
    { toFun := fun y=>∑i,a i*y.val i
      map_zero' := by simp
      map_add' := fun y z=>by simp [mul_add,Finset.sum_add_distrib] }
  map_zero' := by ext y; simp
  map_add' a b := by ext y; simp [add_mul,Finset.sum_add_distrib]

/-- The common constant vector annihilates the actual sum-zero lattice. -/
theorem constant_annihilates (c : ℤ) (y : Cocharacter I) :
    coordinatePair I (constant I c) y=0 := by
  change (∑i,c*y.val i)=0
  rw [←Finset.mul_sum]
  have hy : ∑i,y.val i=0 := y.property
  rw [hy,mul_zero]

def pairing : Character I →+ (Cocharacter I →+ ℤ) :=
  QuotientAddGroup.lift _ (coordinatePair I) (by
    rintro _ ⟨c,rfl⟩
    ext y
    exact constant_annihilates I c y)

@[simp] theorem pairing_class (a : I → ℤ) (y : Cocharacter I) :
    pairing I (classOf I a) y=∑i,a i*y.val i := rfl

def coroot (i j : I) : Cocharacter I :=
  ⟨Pi.single i 1-Pi.single j 1,by
    change (∑k,((Pi.single i 1 : I→ℤ) k-(Pi.single j 1 : I→ℤ) k))=0
    simp [Finset.sum_sub_distrib]⟩

def root (i j : I) : Character I := classOf I (Pi.single i 1-Pi.single j 1)

@[simp] theorem pairing_coroot (a : I → ℤ) (i j : I) :
    pairing I (classOf I a) (coroot I i j)=a i-a j := by
  simp [pairing_class,coroot,mul_sub,Finset.sum_sub_distrib,Pi.single_apply]

@[simp] theorem pairing_root_self (i j : I) (hij : i≠j) :
    pairing I (root I i j) (coroot I i j)=2 := by
  change pairing I (classOf I (Pi.single i 1-Pi.single j 1)) (coroot I i j)=2
  rw [pairing_coroot]
  simp [Pi.single_apply,hij,Ne.symm hij]

/-- Only these literal pairs are roots of the indicated block Levi. -/
def BlockRoot (w : I→ℤ) := {ij : I×I // ij.1≠ij.2 ∧ w ij.1=w ij.2}

def blockRoot (w : I→ℤ) (ij : BlockRoot I w) : Character I := root I ij.val.1 ij.val.2

def blockCoroot (w : I→ℤ) (ij : BlockRoot I w) : Cocharacter I := coroot I ij.val.1 ij.val.2

theorem block_pairing (w : I→ℤ) (ij : BlockRoot I w) :
    pairing I (blockRoot I w ij) (blockCoroot I w ij)=2 :=
  pairing_root_self I _ _ ij.property.1

theorem pairing_zero_iff (i₀ : I) (x : Character I) : pairing I x=0 ↔ x=0 := by
  constructor
  · obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (constant I).range x
    intro hx
    have ha : a=constant I (a i₀) := by
      funext i
      have h := congrArg (fun f : Cocharacter I→+ℤ=>f (coroot I i i₀)) hx
      change pairing I (classOf I a) (coroot I i i₀)=0 at h
      rw [pairing_coroot] at h
      exact sub_eq_zero.mp h
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a i₀,ha.symm⟩
  · rintro rfl
    exact map_zero _

theorem pairing_injective (i₀ : I) : Function.Injective (pairing I) := by
  intro x y h
  apply sub_eq_zero.mp
  apply (pairing_zero_iff I i₀ (x-y)).mp
  rw [map_sub,h,sub_self]

/-- The usual e_i-e_i0 expansion of the actual sum-zero integer vector. -/
theorem coroot_expansion (i₀ : I) (y : Cocharacter I) :
    (∑i,y.val i • coroot I i i₀)=y := by
  apply Subtype.ext
  change (total I).ker.subtype (∑i,y.val i • coroot I i i₀)=y.val
  rw [map_sum]
  funext j
  simp only [map_zsmul,Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_id]
  change (∑i,y.val i*((Pi.single i 1 : I→ℤ) j-(Pi.single i₀ 1 : I→ℤ) j))=y.val j
  simp only [mul_sub,Finset.sum_sub_distrib]
  have hfirst : (∑i,y.val i*(Pi.single i 1 : I→ℤ) j)=y.val j := by
    simp [Pi.single_apply,eq_comm]
  rw [hfirst,←Finset.sum_mul]
  have hy : ∑i,y.val i=0 := y.property
  rw [hy,zero_mul,sub_zero]

theorem pairing_surjective (i₀ : I) : Function.Surjective (pairing I) := by
  intro f
  refine ⟨classOf I (fun i=>f (coroot I i i₀)),?_⟩
  ext y
  rw [pairing_class]
  have h := congrArg f (coroot_expansion I i₀ y)
  simp only [map_sum,map_zsmul,zsmul_eq_mul] at h
  simpa [mul_comm] using h

/-- The literal coordinate pairing identifies X(SL) with the entire
integer dual of Y(SL), rather than with a supplied sublattice. -/
def perfectPairing (i₀ : I) : Character I ≃+ (Cocharacter I →+ ℤ) :=
  AddEquiv.ofBijective (pairing I) ⟨pairing_injective I i₀,pairing_surjective I i₀⟩

section Evaluation
variable (T : Type*) [CommGroup T]

private theorem product_zpow (a : I→ℤ) (t : T) :
    (∏i,t^a i)=t^(∑i,a i) := by
  have h (s : Finset I) : (∏i∈s,t^a i)=t^(∑i∈s,a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [hi,ih,zpow_add]
  exact h Finset.univ

def determinant : (I→T)→*T where
  toFun t := ∏i,t i
  map_one' := by simp
  map_mul' t u := by simp [Finset.prod_mul_distrib]

abbrev DiagonalSL := (determinant I T).ker

def monomialRaw (t : DiagonalSL I T) : (I→ℤ)→+Additive T where
  toFun a := Additive.ofMul (TorusLatticeEvaluationR7.monomial I T a t.val)
  map_zero' := by simp [TorusLatticeEvaluationR7.monomial]
  map_add' a b := TorusLatticeEvaluationR7.monomial_add I T a b t.val

def evaluate (t : DiagonalSL I T) : Character I→+Additive T :=
  QuotientAddGroup.lift _ (monomialRaw I T t) (by
    rintro _ ⟨c,rfl⟩
    change TorusLatticeEvaluationR7.monomial I T (fun _=>c) t.val=1
    rw [TorusLatticeEvaluationR7.monomial_constant]
    have ht : ∏i,t.val i=1 := t.property
    rw [ht,one_zpow])

@[simp] theorem evaluate_class (a : I→ℤ) (t : DiagonalSL I T) :
    Additive.toMul (evaluate I T t (classOf I a))=∏i,t.val i^a i := rfl

def parameter (y : Cocharacter I) (t : T) : DiagonalSL I T :=
  ⟨fun i=>t^y.val i,by
    change (∏i,t^y.val i)=1
    rw [product_zpow]
    have hy : ∑i,y.val i=0 := y.property
    rw [hy,zpow_zero]⟩

theorem evaluate_parameter (x : Character I) (y : Cocharacter I) (t : T) :
    Additive.toMul (evaluate I T (parameter I T y t) x)=t^(pairing I x y) := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (constant I).range x
  change Additive.toMul (evaluate I T (parameter I T y t) (classOf I a))=
    t^(pairing I (classOf I a) y)
  rw [evaluate_class,pairing_class]
  change (∏i,(t^y.val i)^a i)=t^(∑i,a i*y.val i)
  simp only [←zpow_mul,mul_comm]
  exact product_zpow I T _ t

end Evaluation
end Feit.TypeADiagonalLatticesR8
