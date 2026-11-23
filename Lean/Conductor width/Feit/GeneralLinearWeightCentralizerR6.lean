import Feit.IntegerWeightCocharacterLaurentR3
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Universal Laurent centralizers over all commutative coefficient rings.
The proof compares literal coefficients, so it also works over nonreduced
algebras and finite fields. The actual GL subgroup and its base-change maps
are defined by commutation with the universal matrix. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearWeightCentralizerR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
variable (A : Type*) [CommRing A]

def coordinates : Matrix.GeneralLinearGroup I (LaurentPolynomial A) where
  val := Matrix.diagonal (fun i => LaurentPolynomial.T (w i))
  inv := Matrix.diagonal (fun i => LaurentPolynomial.T (-w i))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [← LaurentPolynomial.T_add,add_neg_cancel,LaurentPolynomial.T_zero,
      Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [← LaurentPolynomial.T_add,neg_add_cancel,LaurentPolynomial.T_zero,
      Matrix.diagonal_one]

def constantUnits : Matrix.GeneralLinearGroup I A →*
    Matrix.GeneralLinearGroup I (LaurentPolynomial A) :=
  Matrix.GeneralLinearGroup.map LaurentPolynomial.C

theorem matrix_commutes_iff (g : Matrix I I A) :
    g.map LaurentPolynomial.C * (coordinates I w A).val=
      (coordinates I w A).val * g.map LaurentPolynomial.C ↔
        ∀ i j,w i≠w j → g i j=0 := by
  constructor
  · intro h i j hij
    have he := congrArg (fun m : Matrix I I (LaurentPolynomial A) => m i j) h
    simp only [coordinates,Matrix.mul_diagonal,Matrix.diagonal_mul,
      Matrix.map_apply,LaurentPolynomial.T_mul,← LaurentPolynomial.single_eq_C_mul_T] at he
    have hc := congrArg (fun p : LaurentPolynomial A => p.coeff (w j)) he
    simpa only [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_pos rfl,if_neg hij,ite_true] using hc
  · intro h
    ext i j
    simp only [coordinates,Matrix.mul_diagonal,Matrix.diagonal_mul,
      Matrix.map_apply,LaurentPolynomial.T_mul]
    by_cases hij:w i=w j
    · rw [hij]
    · rw [h i j hij,map_zero,zero_mul,zero_mul]

/-- The actual universal centralizer, not a subgroup defined by a desired
block criterion. The block criterion is proved separately below. -/
def centralizer : Subgroup (Matrix.GeneralLinearGroup I A) :=
  (Subgroup.centralizer ({coordinates I w A} : Set (Matrix.GeneralLinearGroup I
    (LaurentPolynomial A)))).comap (constantUnits I A)

theorem mem_centralizer (g : Matrix.GeneralLinearGroup I A) :
    g∈centralizer I w A ↔ ∀ i j,w i≠w j → g i j=0 := by
  change (∀ h∈({coordinates I w A} : Set (Matrix.GeneralLinearGroup I (LaurentPolynomial A))),
    h*constantUnits I A g=constantUnits I A g*h) ↔ _
  simp only [Set.mem_singleton_iff,forall_eq]
  rw [eq_comm,Units.ext_iff]
  exact matrix_commutes_iff I w A g.val

variable {A} {B : Type*} [CommRing B]

def map (f : A →+* B) : centralizer I w A →* centralizer I w B where
  toFun g := ⟨Matrix.GeneralLinearGroup.map f g.val,by
    apply (mem_centralizer I w B _).mpr
    intro i j hij
    change f (g.val i j)=0
    rw [(mem_centralizer I w A g.val).mp g.property i j hij,map_zero]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ _ _)

theorem map_val (f : A →+* B) (g : centralizer I w A) :
    (map I w f g).val=Matrix.GeneralLinearGroup.map f g.val := rfl

theorem map_id : map I w (RingHom.id A)=MonoidHom.id (centralizer I w A) := by
  apply MonoidHom.ext
  intro g
  rfl

theorem map_comp {C : Type*} [CommRing C] (f : A →+* B) (g : B →+* C) :
    map I w (g.comp f)=(map I w g).comp (map I w f) := by
  apply MonoidHom.ext
  intro x
  rfl

theorem coordinates_field_eq (K : Type*) [Field K] :
    coordinates I w K=IntegerWeightCocharacterLaurentR3.coordinates K w := rfl

end Feit.GeneralLinearWeightCentralizerR6
