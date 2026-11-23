import Feit.GeneralLinearWeightedTriangularR6

/-! The actual weighted triangular subgroup is exactly the subgroup whose
cocharacter conjugation family extends to an invertible polynomial matrix.
This is proved over every commutative algebra by literal Laurent coefficients.
The family at zero is the actual diagonal-block projection. -/

noncomputable section
open scoped Classical Polynomial
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearCocharacterLimitR6
open Matrix GeneralLinearWeightCentralizerR6 GeneralLinearWeightedTriangularR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

def conjugation (g : GeneralLinearGroup I A) : GeneralLinearGroup I (LaurentPolynomial A) :=
  coordinates I w A * GeneralLinearGroup.map LaurentPolynomial.C g * (coordinates I w A)⁻¹

theorem conjugation_entry (g : GeneralLinearGroup I A) (i j : I) :
    (conjugation I w A g).val i j=
      LaurentPolynomial.C (g.val i j)*LaurentPolynomial.T (w i-w j) := by
  change (Matrix.diagonal (fun i : I => (LaurentPolynomial.T (w i) : LaurentPolynomial A)) *
    g.val.map LaurentPolynomial.C * Matrix.diagonal (fun i : I => (LaurentPolynomial.T (-w i) : LaurentPolynomial A))) i j=_
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.map_apply]
  rw [mul_comm (LaurentPolynomial.T (w i)) (LaurentPolynomial.C (g.val i j)),mul_assoc,
    ← LaurentPolynomial.T_add]
  rfl

theorem conjugation_mul (g h : GeneralLinearGroup I A) :
    conjugation I w A (g*h)=conjugation I w A g*conjugation I w A h := by
  unfold conjugation
  rw [map_mul]
  group

theorem conjugation_one : conjugation I w A 1=1 := by simp [conjugation]

def polynomialMatrix (g : triangularGroup I w A) : Matrix I I A[X] :=
  fun i j => Polynomial.monomial (w i-w j).toNat (g.val.val i j)

theorem polynomialMatrix_map (g : triangularGroup I w A) :
    (polynomialMatrix I w A g).map Polynomial.toLaurent=(conjugation I w A g.val).val := by
  apply Matrix.ext
  intro i j
  rw [conjugation_entry]
  change Polynomial.toLaurent (Polynomial.monomial (w i-w j).toNat (g.val.val i j))=_
  rw [Polynomial.toLaurent_C_mul_T]
  by_cases h:0≤w i-w j
  · rw [Int.toNat_of_nonneg h]
  · have hz := (mem_triangularGroup I w A g.val).mp g.property i j (by omega)
    rw [hz,map_zero,zero_mul,zero_mul]

theorem matrix_toLaurent_injective : Function.Injective
    (fun M : Matrix I I A[X] => M.map Polynomial.toLaurent) := by
  intro M N h
  apply Matrix.ext
  intro i j
  apply Polynomial.toLaurent_injective
  exact congrArg (fun P : Matrix I I (LaurentPolynomial A) => P i j) h

def polynomialExtension (g : triangularGroup I w A) : GeneralLinearGroup I A[X] where
  val := polynomialMatrix I w A g
  inv := polynomialMatrix I w A g⁻¹
  val_inv := by
    apply matrix_toLaurent_injective I A
    dsimp only
    rw [Matrix.map_mul,polynomialMatrix_map,polynomialMatrix_map,Matrix.map_one _ (map_zero _) (map_one _)]
    change (conjugation I w A g.val * conjugation I w A g.val⁻¹).val=1
    rw [← conjugation_mul,mul_inv_cancel,conjugation_one]
    rfl
  inv_val := by
    apply matrix_toLaurent_injective I A
    dsimp only
    rw [Matrix.map_mul,polynomialMatrix_map,polynomialMatrix_map,Matrix.map_one _ (map_zero _) (map_one _)]
    change (conjugation I w A g.val⁻¹ * conjugation I w A g.val).val=1
    rw [← conjugation_mul,inv_mul_cancel,conjugation_one]
    rfl

theorem polynomialExtension_map (g : triangularGroup I w A) :
    GeneralLinearGroup.map Polynomial.toLaurent (polynomialExtension I w A g)=conjugation I w A g.val :=
  Units.ext (polynomialMatrix_map I w A g)

theorem negative_toLaurent_coeff (p : A[X]) (z : ℤ) (hz:z<0) :
    p.toLaurent.coeff z=0 := by
  apply Finsupp.notMem_support_iff.mp
  rw [LaurentPolynomial.support_coeff_toLaurent]
  intro h
  obtain ⟨m,hm,he⟩ := Finset.mem_map.mp h
  have hnonneg : 0≤(m:ℤ) := Int.natCast_nonneg m
  change (m:ℤ)=z at he
  omega

theorem extends_iff (g : GeneralLinearGroup I A) :
    (∃ h : GeneralLinearGroup I A[X],GeneralLinearGroup.map Polynomial.toLaurent h=conjugation I w A g) ↔
      g∈triangularGroup I w A := by
  constructor
  · rintro ⟨h,hh⟩
    apply (mem_triangularGroup I w A g).mpr
    intro i j hij
    have he := congrArg (fun x : GeneralLinearGroup I (LaurentPolynomial A) => x.val i j) hh
    rw [conjugation_entry] at he
    have hc := congrArg (fun p : LaurentPolynomial A => p.coeff (w i-w j)) he
    change (h.val i j).toLaurent.coeff (w i-w j)=
      (LaurentPolynomial.C (g.val i j)*LaurentPolynomial.T (w i-w j)).coeff (w i-w j) at hc
    rw [negative_toLaurent_coeff A (h.val i j) (w i-w j) (by omega),
      ← LaurentPolynomial.single_eq_C_mul_T] at hc
    simpa only [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_pos rfl,ite_true] using hc.symm
  · intro hg
    exact ⟨polynomialExtension I w A ⟨g,hg⟩,polynomialExtension_map I w A ⟨g,hg⟩⟩

theorem extension_unique (g : triangularGroup I w A) (h : GeneralLinearGroup I A[X])
    (hh : GeneralLinearGroup.map Polynomial.toLaurent h=conjugation I w A g.val) :
    h=polynomialExtension I w A g := by
  apply Units.ext
  apply matrix_toLaurent_injective I A
  exact congrArg Units.val (hh.trans (polynomialExtension_map I w A g).symm)

theorem extension_at_zero (g : triangularGroup I w A) :
    GeneralLinearGroup.map (Polynomial.evalRingHom 0) (polynomialExtension I w A g)=
      (projection I w A g).val := by
  apply Units.ext
  ext i j
  change Polynomial.eval 0 (Polynomial.monomial (w i-w j).toNat (g.val.val i j))=
    if w i=w j then g.val.val i j else 0
  rw [Polynomial.eval_monomial]
  by_cases hij:w i=w j
  · simp [hij]
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hz := (mem_triangularGroup I w A g.val).mp g.property i j hlt
      simp [hz,hij]
    · have hn : (w i-w j).toNat≠0 := by omega
      simp [hij,hn]

end Feit.GeneralLinearCocharacterLimitR6
