import Feit.FiniteSchurKillComplR6
import Feit.HallLittlewoodAlphabetStabilityR6
import Feit.FiniteSchurHomogeneityR3

/-! Literal zero-variable specialization of the actual finite Schur
polynomials. The alphabet evaluation is identified with killCompl for the
actual inclusion of the first m variables. Complete symmetric, signed-index,
Jacobi--Trudi and Schur identities follow from the proved monomial argument.
The final padded-coordinate identity retains the same actual Young diagram.
No Hall--Littlewood or Schur stability premise is used in these proofs. -/

noncomputable section
namespace Feit.FiniteSchurAlphabetStabilityR6
open MvPolynomial FiniteJacobiTrudiR3 FiniteSchurKillComplR6
open HallLittlewoodAlphabetStabilityR6 PartitionShapeEquivalenceR3

variable (R : Type*) [CommRing R]

theorem zeroTruncate_eq_killCompl (m n : ℕ) (hmn : m ≤ n) :
    zeroTruncate R m n =
      (MvPolynomial.killCompl (R := R) (Fin.castLE_injective hmn)).toRingHom := by
  classical
  apply MvPolynomial.ringHom_ext
  · intro r
    exact (zeroTruncate_C R m n r).trans (MvPolynomial.killCompl_C _ r).symm
  · intro i
    by_cases hi : i.val < m
    · let x : Fin m := ⟨i.val, hi⟩
      have he : Fin.castLE hmn x = i := Fin.ext rfl
      have hk : MvPolynomial.killCompl (R := R) (Fin.castLE_injective hmn)
          (MvPolynomial.X (Fin.castLE hmn x)) = MvPolynomial.X x := by
        simpa only [MvPolynomial.rename_X] using
          MvPolynomial.killCompl_rename_app (Fin.castLE_injective hmn) (MvPolynomial.X x)
      rw [he] at hk
      rw [zeroTruncate_X, dif_pos hi]
      change MvPolynomial.X x =
        MvPolynomial.killCompl (R := R) (Fin.castLE_injective hmn) (MvPolynomial.X i)
      exact hk.symm
    · have hout : i ∉ Set.range (Fin.castLE hmn) := by
        rintro ⟨x, hx⟩
        apply hi
        have hv : x.val = i.val := congrArg Fin.val hx
        exact hv ▸ x.isLt
      simp [zeroTruncate_X, hi, MvPolynomial.killCompl, hout]

theorem zeroTruncate_hsymm (m n d : ℕ) (hmn : m ≤ n) :
    zeroTruncate R m n (MvPolynomial.hsymm (Fin n) R d) =
      MvPolynomial.hsymm (Fin m) R d := by
  rw [zeroTruncate_eq_killCompl R m n hmn]
  exact killCompl_hsymm R (Fin.castLE hmn) (Fin.castLE_injective hmn) d

theorem zeroTruncate_h (m n : ℕ) (hmn : m ≤ n) (d : ℤ) :
    zeroTruncate R m n (h (Fin n) R d) = h (Fin m) R d := by
  rw [zeroTruncate_eq_killCompl R m n hmn]
  exact killCompl_h R (Fin.castLE hmn) (Fin.castLE_injective hmn) d

theorem zeroTruncate_jacobiTrudi (m n : ℕ) (hmn : m ≤ n)
    {r : ℕ} (mu : Fin r → ℕ) :
    zeroTruncate R m n (jacobiTrudi (Fin n) R mu) = jacobiTrudi (Fin m) R mu := by
  rw [zeroTruncate_eq_killCompl R m n hmn]
  exact killCompl_jacobiTrudi R (Fin.castLE hmn) (Fin.castLE_injective hmn) mu

theorem zeroTruncate_schur (m n : ℕ) (hmn : m ≤ n) (mu : YoungDiagram) :
    zeroTruncate R m n (schur (Fin n) R mu) = schur (Fin m) R mu := by
  rw [zeroTruncate_eq_killCompl R m n hmn]
  exact killCompl_schur R (Fin.castLE hmn) (Fin.castLE_injective hmn) mu

/-- Alphabet truncation and actual finite padded shape coordinates commute. -/
theorem zeroTruncate_schurVector (m n d : ℕ) (hdm : d ≤ m) (hmn : m ≤ n)
    (mu : PartitionJordanStringsR3.PartitionOf d) :
    zeroTruncate R m n
      (FiniteSchurHomogeneityR3.schurVector R n d
        ((allEquiv n d (hdm.trans hmn)).symm mu)).val =
      (FiniteSchurHomogeneityR3.schurVector R m d
        ((allEquiv m d hdm).symm mu)).val := by
  change zeroTruncate R m n
    (jacobiTrudi (Fin n) R (fun i : Fin n => mu.val.rowLen i.val)) =
      jacobiTrudi (Fin m) R (fun i : Fin m => mu.val.rowLen i.val)
  rw [zeroTruncate_jacobiTrudi R m n hmn]
  have hm : mu.val.colLen 0 ≤ m :=
    (colLen_le_card mu.val 0).trans (mu.property.le.trans hdm)
  exact FiniteSchurPaddingR3.jacobiTrudi_rows_eq (Fin m) R mu.val n m
    (hm.trans hmn) hm

end Feit.FiniteSchurAlphabetStabilityR6
