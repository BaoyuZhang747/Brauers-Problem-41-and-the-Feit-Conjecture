import Feit.GeneralLinearWeightCentralizerR6

/-! The literal universal Laurent centralizer equals centralization of the
integer-weight cocharacter on every unit over every coefficient-ring extension.
This functorial test includes nonreduced and disconnected rings; finite-field
points alone are not used to distinguish integer weights. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearCocharacterPointsR6
open Matrix GeneralLinearWeightCentralizerR6

universe u v
variable (I : Type v) [Fintype I] [DecidableEq I] (w : I → ℤ)
variable (A : Type u) [CommRing A]

def pointDiagonal (t : Aˣ) : GeneralLinearGroup I A where
  val := Matrix.diagonal (fun i => ((t ^ w i : Aˣ) : A))
  inv := Matrix.diagonal (fun i => (((t ^ w i)⁻¹ : Aˣ) : A))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i => ((t ^ w i : Aˣ) : A) * (((t ^ w i)⁻¹ : Aˣ) : A)) =
        (fun _ : I => (1 : A)) := funext fun i => Units.val_inv (t ^ w i)
    rw [h,Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i => (((t ^ w i)⁻¹ : Aˣ) : A) * ((t ^ w i : Aˣ) : A)) =
        (fun _ : I => (1 : A)) := funext fun i => Units.inv_val (t ^ w i)
    rw [h,Matrix.diagonal_one]

def pointCocharacter : Aˣ →* GeneralLinearGroup I A where
  toFun := pointDiagonal I w A
  map_one' := by
    apply Units.ext
    simp [pointDiagonal]
  map_mul' t s := by
    apply Units.ext
    change Matrix.diagonal (fun i => (((t*s)^w i : Aˣ) : A)) =
      Matrix.diagonal (fun i => ((t^w i : Aˣ) : A)) *
        Matrix.diagonal (fun i => ((s^w i : Aˣ) : A))
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_zpow,Units.val_mul]

theorem point_matrix (t : Aˣ) :
    (pointCocharacter I w A t).val=Matrix.diagonal (fun i => ((t^w i : Aˣ) : A)) := rfl

theorem commutes_of_mem (g : centralizer I w A) (t : Aˣ) :
    g.val*pointCocharacter I w A t=pointCocharacter I w A t*g.val := by
  apply Units.ext
  ext i j
  simp only [Units.val_mul,point_matrix,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hij : w i=w j
  · rw [hij,mul_comm]
  · rw [(mem_centralizer I w A g.val).mp g.property i j hij,zero_mul,mul_zero]

def variableUnit : (LaurentPolynomial A)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; norm_num
  inv_val := by rw [← LaurentPolynomial.T_add]; norm_num

theorem variableUnit_zpow (n : ℤ) :
    ((variableUnit A)^n).val=LaurentPolynomial.T n := by
  cases n with
  | ofNat m => simp [variableUnit,zpow_natCast]
  | negSucc m =>
      simp only [zpow_negSucc,← inv_pow,Units.val_pow_eq_pow_val]
      change (LaurentPolynomial.T (-1) : LaurentPolynomial A)^(m+1)=_
      rw [LaurentPolynomial.T_pow]
      congr 1
      omega

theorem point_variable :
    pointCocharacter I w (LaurentPolynomial A) (variableUnit A)=coordinates I w A := by
  apply Units.ext
  rw [point_matrix]
  change Matrix.diagonal (fun i => ((variableUnit A)^w i).val)=
    Matrix.diagonal (fun i => LaurentPolynomial.T (w i))
  congr 1
  funext i
  exact variableUnit_zpow A (w i)

/-- Centralization is tested on all coefficient extensions, rather than only
on the base ring's unit group. The reverse implication uses the actual generic
Laurent unit, so nilpotents and finite base fields cause no loss of information. -/
theorem mem_iff_all_extensions (g : GeneralLinearGroup I A) :
    g∈centralizer I w A ↔
      ∀ (B : Type u) [CommRing B] (f : A →+* B) (t : Bˣ),
        GeneralLinearGroup.map f g * pointCocharacter I w B t=
          pointCocharacter I w B t * GeneralLinearGroup.map f g := by
  constructor
  · intro hg B _ f t
    exact commutes_of_mem I w B (GeneralLinearWeightCentralizerR6.map I w f ⟨g,hg⟩) t
  · intro h
    have hc := h (LaurentPolynomial A) LaurentPolynomial.C (variableUnit A)
    rw [point_variable] at hc
    apply (mem_centralizer I w A g).mpr
    apply (matrix_commutes_iff I w A g.val).mp
    exact congrArg Units.val hc

end Feit.GeneralLinearCocharacterPointsR6
