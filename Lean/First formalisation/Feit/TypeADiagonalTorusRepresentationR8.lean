import Feit.TypeABlockRootDatumR8
import Feit.ImportedRingTheoryHopfAlgebraMonoidAlgebraR6

/-! Actual diagonal torus points and their group-coordinate rings. The
determinant-one tuples represent the quotient character lattice, and the
diagonal quotient uses ONE common scalar subgroup. The coordinate-ring
equivalences retain literal monomial values over arbitrary commutative
coefficient algebras. No PGL scheme or series is defined by pullback. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeADiagonalTorusRepresentationR8
open TypeADiagonalLatticesR8 TypeABlockRootDatumR8
variable (I : Type*) [Fintype I] [DecidableEq I]
variable (T : Type*) [CommGroup T]

def specialTuple (f : Character I→+Additive T) : DiagonalSL I T :=
  ⟨fun i=>Additive.toMul (f (classOf I (Pi.single i 1))),by
    have h := congrArg f (sum_coordinate_classes I)
    have he := congrArg Additive.toMul h
    simpa [determinant] using he⟩

def specialPointsEquiv : DiagonalSL I T ≃ (Character I→+Additive T) where
  toFun := evaluate I T
  invFun := specialTuple I T
  left_inv t := by
    apply Subtype.ext
    funext i
    change (∏j,t.val j^(Pi.single i 1 : I→ℤ) j)=t.val i
    simp [Pi.single_apply]
  right_inv f := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (constant I).range x
    apply Additive.toMul.injective
    change (∏i,Additive.toMul (f (classOf I (Pi.single i 1)))^a i)=
      Additive.toMul (f (classOf I a))
    have h := congrArg (fun x=>Additive.toMul (f x)) (class_expansion I a)
    simpa using h

def commonScalar : T→*(I→T) where
  toFun t := fun _=>t
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev ProjectiveDiagonal := (I→T) ⧸ (commonScalar I T).range

def projectiveEvaluationRaw (t : I→T) : Cocharacter I→+Additive T where
  toFun y := Additive.ofMul (∏i,t i^y.val i)
  map_zero' := by simp
  map_add' y z := by
    change (∏i,t i^(y.val i+z.val i))=(∏i,t i^y.val i)*(∏i,t i^z.val i)
    simp [zpow_add,Finset.prod_mul_distrib]

@[simp] theorem projectiveEvaluation_coroot (t : I→T) (i j : I) :
    Additive.toMul (projectiveEvaluationRaw I T t (coroot I i j))=t i/t j := by
  change (∏k,t k^((Pi.single i 1 : I→ℤ) k-(Pi.single j 1 : I→ℤ) k))=t i/t j
  simp only [zpow_sub,←div_eq_mul_inv,Finset.prod_div_distrib]
  simp [Pi.single_apply]

def projectiveEvaluationHom : (I→T)→*Multiplicative (Cocharacter I→+Additive T) where
  toFun t := Multiplicative.ofAdd (projectiveEvaluationRaw I T t)
  map_one' := by ext y; simp [projectiveEvaluationRaw]
  map_mul' t u := by
    ext y
    change (∏i,(t i*u i)^y.val i)=(∏i,t i^y.val i)*(∏i,u i^y.val i)
    simp [mul_zpow,Finset.prod_mul_distrib]

def projectiveEvaluation : ProjectiveDiagonal I T→*
    Multiplicative (Cocharacter I→+Additive T) :=
  QuotientGroup.lift _ (projectiveEvaluationHom I T) (by
    rintro _ ⟨c,rfl⟩
    ext y
    change (∏i,c^y.val i)=1
    have h : (∏i,c^y.val i)=c^(∑i,y.val i) := by
      have hs (s : Finset I) : (∏i∈s,c^y.val i)=c^(∑i∈s,y.val i) := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih => simp [hi,ih,zpow_add]
      exact hs Finset.univ
    have hy : ∑i,y.val i=0 := y.property
    rw [h,hy,zpow_zero])

theorem projectiveEvaluation_injective (i₀ : I) :
    Function.Injective (projectiveEvaluation I T) := by
  intro x y h
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (commonScalar I T).range x
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (commonScalar I T).range y
  have hr (i : I) : t i/t i₀=u i/u i₀ := by
    have he := congrArg (fun f : Multiplicative (Cocharacter I→+Additive T)=>
      Additive.toMul (f.toAdd (coroot I i i₀))) h
    exact (projectiveEvaluation_coroot I T t i i₀).symm.trans
      (he.trans (projectiveEvaluation_coroot I T u i i₀))
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨t i₀/u i₀,?_⟩
  funext i
  change t i₀/u i₀=t i/u i
  have he := div_eq_div_iff_mul_eq_mul.mp (hr i)
  apply div_eq_div_iff_mul_eq_mul.mpr
  simpa [mul_comm] using he.symm

theorem projectiveEvaluation_surjective (i₀ : I) :
    Function.Surjective (projectiveEvaluation I T) := by
  intro f
  let t : I→T := fun i=>Additive.toMul (f.toAdd (coroot I i i₀))
  refine ⟨QuotientGroup.mk' (commonScalar I T).range t,?_⟩
  apply Multiplicative.toAdd.injective
  ext y
  apply Additive.toMul.injective
  change (∏i,t i^y.val i)=Additive.toMul (f.toAdd y)
  have h := congrArg (fun y=>Additive.toMul (f.toAdd y)) (coroot_expansion I i₀ y)
  simpa [t] using h

def projectivePointsEquiv (i₀ : I) : ProjectiveDiagonal I T ≃*
    Multiplicative (Cocharacter I→+Additive T) :=
  MulEquiv.ofBijective (projectiveEvaluation I T)
    ⟨projectiveEvaluation_injective I T i₀,projectiveEvaluation_surjective I T i₀⟩

section CoordinateAlgebra
variable (K A : Type*) [CommRing K] [CommRing A] [Algebra K A]

/-- The actual group-algebra universal property, with its values retained
as units rather than merely nonzero field elements. -/
def groupAlgebraPoints (M : Type*) [AddCommGroup M] :
    (AddMonoidAlgebra K M→ₐ[K]A) ≃ (M→+Additive Aˣ) :=
  (AddMonoidAlgebra.lift K A M).symm.trans
    ((MonoidHom.toHomUnitsMulEquiv).toEquiv.trans MonoidHom.toAdditiveRight)

abbrev SpecialCoordinateRing := AddMonoidAlgebra K (Character I)
abbrev ProjectiveCoordinateRing := AddMonoidAlgebra K (Cocharacter I)

def specialCoordinatePoints :
    (SpecialCoordinateRing I K→ₐ[K]A) ≃ DiagonalSL I Aˣ :=
  (groupAlgebraPoints K A (Character I)).trans (specialPointsEquiv I Aˣ).symm

def projectiveCoordinatePoints (i₀ : I) :
    (ProjectiveCoordinateRing I K→ₐ[K]A) ≃ ProjectiveDiagonal I Aˣ :=
  (groupAlgebraPoints K A (Cocharacter I)).trans
    (Multiplicative.ofAdd.trans (projectivePointsEquiv I Aˣ i₀).symm.toEquiv)

@[simp] theorem special_coordinate_value (f : SpecialCoordinateRing I K→ₐ[K]A)
    (a : I→ℤ) :
    f (AddMonoidAlgebra.single (classOf I a) 1)=
      ↑(∏i,(specialCoordinatePoints I K A f).val i^a i) := by
  have h := (specialPointsEquiv I Aˣ).apply_symm_apply
    (groupAlgebraPoints K A (Character I) f)
  have he := congrArg (fun g : Character I→+Additive Aˣ=>
    ((Additive.toMul (g (classOf I a)) : Aˣ) : A)) h
  exact he.symm

end CoordinateAlgebra
end Feit.TypeADiagonalTorusRepresentationR8
