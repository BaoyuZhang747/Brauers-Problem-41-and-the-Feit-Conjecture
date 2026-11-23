import Feit.ProjectiveDiagonalCentralizerR6
import Feit.IntegerWeightCocharacterLaurentR3
import Feit.WeightedZeroGradeUnitsR3

/-! Two genuine full scalar-stabilizer orbits yield an explicit balanced
integer cocharacter and a proper equal-weight matrix subgroup containing the
full projective-centralizer preimage. Determinant one holds over the Laurent
coordinate ring itself. No algebraic connectedness or quasi-isolation
predicate is introduced. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.ProjectiveCentralizerCocharacterR6
open Matrix FullProjectiveCentralizerR6 ProjectiveDiagonalCentralizerR6
open WeightedScalarStabilizerR6 WeightedZeroGradeUnitsR3 MatrixPermutationConjugationR3

variable (K I : Type*) [Field K] [Fintype I] [DecidableEq I]
  (lam : I→Kˣ) (a : Kˣ)

def orbitIndices : Finset I :=
  Finset.univ.filter (fun i => a⁻¹*lam i∈stabilizer (multiplicity K I lam))

def weights (i : I) : ℤ :=
  (if a⁻¹*lam i∈stabilizer (multiplicity K I lam) then (Fintype.card I : ℤ) else 0)-
    (orbitIndices K I lam a).card

omit [DecidableEq I] in
theorem weights_sum : ∑i : I, weights K I lam a i=0 := by
  have hc : (∑i : I, if a⁻¹*lam i∈stabilizer (multiplicity K I lam)
      then (Fintype.card I : ℤ) else 0)=
        ((orbitIndices K I lam a).card:ℤ)*(Fintype.card I : ℤ) := by
    rw [← Finset.sum_filter]
    simp only [orbitIndices,Finset.sum_const,nsmul_eq_mul]
  simp only [weights,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  rw [hc,Finset.card_univ]
  ring

theorem orbit_mul_iff (z : Kˣ) (hz : z∈stabilizer (multiplicity K I lam)) (x : Kˣ) :
    a⁻¹*(z*x)∈stabilizer (multiplicity K I lam) ↔ a⁻¹*x∈stabilizer (multiplicity K I lam) := by
  constructor
  · intro hx
    have hh := (stabilizer (multiplicity K I lam)).mul_mem
      ((stabilizer (multiplicity K I lam)).inv_mem hz) hx
    have he : z⁻¹*(a⁻¹*(z*x))=a⁻¹*x := by
      calc
        _ = a⁻¹*(z⁻¹*(z*x)) := by ac_rfl
        _ = _ := by rw [inv_mul_cancel_left]
    rw [he] at hh
    exact hh
  · intro hx
    have hh := (stabilizer (multiplicity K I lam)).mul_mem hz hx
    have he : z*(a⁻¹*x)=a⁻¹*(z*x) := by ac_rfl
    rw [he] at hh
    exact hh

theorem weights_eq_of_twisted (z : Kˣ) (hz : z∈stabilizer (multiplicity K I lam))
    (i j : I) (hij : lam j=z*lam i) : weights K I lam a j=weights K I lam a i := by
  simp only [weights,hij,orbit_mul_iff K I lam a z hz]

theorem fullCentralizer_le_degreeZero : fullCentralizer K I (diagonalUnit K I lam) ≤
    degreeZeroUnits (weights K I lam a) K := by
  intro g hg i j hij
  by_contra hn
  obtain ⟨z,hz⟩ := (mem_fullCentralizer_iff K I _ _).mp hg
  have hH := scalar_mem_stabilizer K I lam g z hz
  have he := weights_eq_of_twisted K I lam a z hH i j
    ((twisted_commutes_iff K I lam g z).mp hz i j hn)
  exact hij (by omega)

theorem commutes_cocharacter (g : fullCentralizer K I (diagonalUnit K I lam)) (t : Kˣ) :
    g.val*IntegerWeightCocharacterR3.cocharacter K (weights K I lam a) t=
      IntegerWeightCocharacterR3.cocharacter K (weights K I lam a) t*g.val := by
  have hg := fullCentralizer_le_degreeZero K I lam a g.property
  apply Units.ext
  ext i j
  simp only [Units.val_mul,IntegerWeightCocharacterR3.cocharacter_matrix,
    Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hw : weights K I lam a i=weights K I lam a j
  · rw [hw,mul_comm]
  · rw [hg i j (sub_ne_zero.mpr hw),zero_mul,mul_zero]

theorem determinant_coordinates :
    (IntegerWeightCocharacterLaurentR3.coordinates K (weights K I lam a)).val.det=1 :=
  IntegerWeightCocharacterLaurentR3.determinant_coordinates_eq_one K _ (weights_sum K I lam a)

theorem determinant_cocharacter (t : Kˣ) :
    (IntegerWeightCocharacterR3.cocharacter K (weights K I lam a) t).val.det=1 :=
  IntegerWeightCocharacterLaurentR3.determinant_cocharacter_eq_one K _ (weights_sum K I lam a) t

omit [DecidableEq I] in
theorem weights_ne (i j : I)
    (hi : a⁻¹*lam i∈stabilizer (multiplicity K I lam))
    (hj : a⁻¹*lam j∉stabilizer (multiplicity K I lam)) :
    weights K I lam a i≠weights K I lam a j := by
  have hcard : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  simp only [weights,if_pos hi,if_neg hj]
  omega

theorem coordinates_not_scalar (i j : I)
    (hi : a⁻¹*lam i∈stabilizer (multiplicity K I lam))
    (hj : a⁻¹*lam j∉stabilizer (multiplicity K I lam)) (c : LaurentPolynomial K) :
    (IntegerWeightCocharacterLaurentR3.coordinates K (weights K I lam a)).val≠Matrix.scalar I c := by
  intro h
  have he (k : I) : LaurentPolynomial.T (weights K I lam a k)=(c : LaurentPolynomial K) := by
    have hk := congrArg (fun A : Matrix I I (LaurentPolynomial K) => A k k) h
    simpa only [IntegerWeightCocharacterLaurentR3.coordinates_matrix,Matrix.scalar_apply,
      Matrix.diagonal_apply_eq] using hk
  have hd := congrArg LaurentPolynomial.degree ((he i).trans (he j).symm)
  simp only [LaurentPolynomial.degree_T,WithBot.coe_inj] at hd
  exact weights_ne K I lam a i j hi hj hd

theorem degreeZero_proper (i j : I)
    (hi : a⁻¹*lam i∈stabilizer (multiplicity K I lam))
    (hj : a⁻¹*lam j∉stabilizer (multiplicity K I lam)) :
    degreeZeroUnits (weights K I lam a) K≠⊤ := by
  intro he
  have hmem : permutationUnit K (Equiv.swap i j)∈degreeZeroUnits (weights K I lam a) K := by
    rw [he]
    trivial
  have hz := hmem i j (sub_ne_zero.mpr (weights_ne K I lam a i j hi hj))
  simp [permutationUnit_apply] at hz

theorem two_orbits_proper (i j : I)
    (hij : (lam i)⁻¹*lam j∉stabilizer (multiplicity K I lam)) :
    fullCentralizer K I (diagonalUnit K I lam) ≤ degreeZeroUnits (weights K I lam (lam i)) K ∧
      degreeZeroUnits (weights K I lam (lam i)) K≠⊤ :=
  ⟨fullCentralizer_le_degreeZero K I lam (lam i),
    degreeZero_proper K I lam (lam i) i j (by simp) hij⟩

end Feit.ProjectiveCentralizerCocharacterR6
