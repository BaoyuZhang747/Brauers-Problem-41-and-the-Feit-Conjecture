import Feit.FullProjectiveCentralizerR6
import Feit.WeightedScalarStabilizerR6
import Feit.MatrixPermutationConjugationR3
import Mathlib.Data.Fintype.EquivFin

/-! The scalar multiplier image of the actual full projective centralizer of
a diagonal unit is exactly the full multiplicity stabilizer. Representatives
are genuine permutation matrices built from the equal-size eigenvalue fibers. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.ProjectiveDiagonalCentralizerR6
open Matrix FullProjectiveCentralizerR6 WeightedScalarStabilizerR6
open MatrixPermutationConjugationR3

variable (K I : Type*) [Field K] [Fintype I] [DecidableEq I]
  (lam : I→Kˣ)

def diagonalUnit : GeneralLinearGroup I K where
  val := Matrix.diagonal (fun i => (lam i:K))
  inv := Matrix.diagonal (fun i => ((lam i)⁻¹:Kˣ))
  val_inv := by rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_eq_one]; funext i; simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_eq_one]; funext i; simp

def multiplicity (x : Kˣ) : ℕ := Fintype.card {i : I // lam i=x}

theorem twisted_commutes_iff (g : GeneralLinearGroup I K) (z : Kˣ) :
    g*diagonalUnit K I lam=GeneralLinearGroup.scalar I z*diagonalUnit K I lam*g ↔
      ∀ i j, g.val i j≠0 → lam j=z*lam i := by
  constructor
  · intro h i j hn
    have he := congrArg (fun A : GeneralLinearGroup I K => A.val i j) h
    simp only [Units.val_mul,diagonalUnit,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
      Matrix.diagonal_mul_diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul] at he
    apply Units.ext
    exact mul_left_cancel₀ hn (he.trans (mul_comm _ _))
  · intro h
    apply Units.ext
    ext i j
    simp only [Units.val_mul,diagonalUnit,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
      Matrix.diagonal_mul_diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases hn : g.val i j=0
    · simp [hn]
    · have he := congrArg (fun u : Kˣ => (u:K)) (h i j hn)
      rw [he,Units.val_mul]
      ring

theorem mem_fullCentralizer_iff_entries (g : GeneralLinearGroup I K) :
    g∈fullCentralizer K I (diagonalUnit K I lam) ↔
      ∃ z : Kˣ, ∀ i j, g.val i j≠0 → lam j=z*lam i := by
  rw [mem_fullCentralizer_iff]
  simp_rw [twisted_commutes_iff]

theorem mem_ordinaryCentralizer_iff_entries (g : GeneralLinearGroup I K) :
    g∈Subgroup.centralizer {diagonalUnit K I lam} ↔
      ∀ i j, lam i≠lam j → g.val i j=0 := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  have he := twisted_commutes_iff K I lam g 1
  simp only [map_one,one_mul] at he
  rw [he]
  constructor
  · intro h i j hn
    by_contra hg
    exact hn (h i j hg).symm
  · intro h i j hg
    by_contra hn
    exact hg (h i j (Ne.symm hn))

theorem exists_nonzero_permutation (g : GeneralLinearGroup I K) :
    ∃ e : Equiv.Perm I, ∀ i, g.val (e i) i≠0 := by
  have hd := GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_apply'] at hd
  obtain ⟨e,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hp := (mul_ne_zero_iff.mp he).2
  exact ⟨e,fun i => (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)⟩

theorem scalar_mem_stabilizer (g : GeneralLinearGroup I K) (z : Kˣ)
    (hg : g*diagonalUnit K I lam=GeneralLinearGroup.scalar I z*diagonalUnit K I lam*g) :
    z∈stabilizer (multiplicity K I lam) := by
  obtain ⟨e,he⟩ := exists_nonzero_permutation K I g
  have hl : ∀ i,lam i=z*lam (e i) := fun i => (twisted_commutes_iff K I lam g z).mp hg (e i) i (he i)
  intro x
  apply Fintype.card_congr
  exact e.subtypeEquiv (fun i => by rw [hl i,mul_left_cancel_iff])

def fiberMatching (z : Kˣ) (hz : z∈stabilizer (multiplicity K I lam)) (x : Kˣ) :
    {i : I // lam i=x} ≃ {i : I // z*lam i=x} :=
  (Fintype.equivOfCardEq ((stabilizer (multiplicity K I lam)).inv_mem hz x).symm).trans
    (Equiv.subtypeEquivRight (fun i => show lam i=z⁻¹*x ↔ z*lam i=x from by
      constructor
      · intro hi
        rw [hi,mul_inv_cancel_left]
      · intro hi
        calc
          lam i=z⁻¹*(z*lam i) := (inv_mul_cancel_left z (lam i)).symm
          _ = z⁻¹*x := congrArg (fun y => z⁻¹*y) hi))

def matchingPermutation (z : Kˣ) (hz : z∈stabilizer (multiplicity K I lam)) : Equiv.Perm I :=
  Equiv.ofFiberEquiv (fiberMatching K I lam z hz)

omit [DecidableEq I] in
theorem matchingPermutation_spec (z : Kˣ) (hz : z∈stabilizer (multiplicity K I lam)) (i : I) :
    lam i=z*lam (matchingPermutation K I lam z hz i) :=
  (Equiv.ofFiberEquiv_map (fiberMatching K I lam z hz) i).symm

def representative (z : Kˣ) (hz : z∈stabilizer (multiplicity K I lam)) : GeneralLinearGroup I K :=
  permutationUnit K (matchingPermutation K I lam z hz)

theorem representative_spec (z : Kˣ) (hz : z∈stabilizer (multiplicity K I lam)) :
    representative K I lam z hz*diagonalUnit K I lam=
      GeneralLinearGroup.scalar I z*diagonalUnit K I lam*representative K I lam z hz := by
  apply (twisted_commutes_iff K I lam _ z).mpr
  intro i j hn
  have hij : (matchingPermutation K I lam z hz).symm i=j := by
    by_contra he
    exact hn (by simp [representative,permutationUnit_apply,he])
  rw [← hij]
  simpa only [Equiv.apply_symm_apply] using
    matchingPermutation_spec K I lam z hz ((matchingPermutation K I lam z hz).symm i)

theorem representative_mem (z : Kˣ) (hz : z∈stabilizer (multiplicity K I lam)) :
    representative K I lam z hz∈fullCentralizer K I (diagonalUnit K I lam) :=
  (mem_fullCentralizer_iff K I _ _).mpr ⟨z,representative_spec K I lam z hz⟩

variable [Nonempty I]

theorem multiplier_range : (multiplierHom K I (diagonalUnit K I lam)).range=
    stabilizer (multiplicity K I lam) := by
  ext z
  constructor
  · rintro ⟨g,rfl⟩
    exact scalar_mem_stabilizer K I lam g.val _ (multiplier_spec K I _ g)
  · intro hz
    refine ⟨⟨representative K I lam z hz,representative_mem K I lam z hz⟩,?_⟩
    exact (multiplier_eq_iff K I _ _ z).mpr (representative_spec K I lam z hz)

end Feit.ProjectiveDiagonalCentralizerR6
