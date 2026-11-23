import Feit.ProjectiveDualityReturnR2
import Feit.InvariantProjectiveOperators

/-!
# A genuine quotient cochain from associated projective operators

Two normalized associated systems with the same irreducible normal
representation differ by one scalar function on the actual quotient. The
function is constructed using Schur's lemma and the checked transversal;
neither its existence nor its quotient descent is assumed.
-/

noncomputable section
namespace Feit.ProjectiveMatrixDuality

variable {G ι : Type*} [Group G] [Finite G]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (N : Subgroup G) [N.Normal]
  (ρ : Representation ℂ N (ι → ℂ)) [Representation.IsIrreducible ρ]

omit [Finite G] [N.Normal] in
theorem exists_scalar_of_conjugations_eq (A B : (Matrix ι ι ℂ)ˣ)
    (h : ∀ n, MulAut.conj A (representationMatrix ρ n) =
      MulAut.conj B (representationMatrix ρ n)) :
    ∃ a : ℂˣ, A = scalar a * B := by
  have hc : ∀ n, (B⁻¹ * A) * representationMatrix ρ n =
      representationMatrix ρ n * (B⁻¹ * A) := by
    intro n
    have hh := congrArg (fun z => B⁻¹ * z * A) (h n)
    simpa only [MulAut.conj_apply, mul_assoc, inv_mul_cancel_left,
      inv_mul_cancel, mul_one] using hh
  obtain ⟨a, ha⟩ := Feit.scalar_matrix_of_commutes ρ (B⁻¹ * A : (Matrix ι ι ℂ)ˣ)
    (fun n => by simpa only [Units.val_mul, representationMatrix_coe]
      using congrArg Units.val (hc n))
  have ha0 : a ≠ 0 := by
    intro hzero
    exact (B⁻¹ * A).ne_zero (by simpa [hzero] using ha)
  have hu : B⁻¹ * A = scalar (ι := ι) (Units.mk0 a ha0) := by
    apply Units.ext
    simpa only [scalar_coe, Units.val_mk0] using ha
  refine ⟨Units.mk0 a ha0, ?_⟩
  rw [(scalar_commute (Units.mk0 a ha0) B).eq, ← hu]
  simp only [mul_inv_cancel_left]

/-- One quotient-indexed cochain is forced by the two actual associated
systems, with normalization derived from their identity operators. -/
theorem exists_quotient_scalar
    (P Q : G → (Matrix ι ι ℂ)ˣ) (hPone : P 1 = 1) (hQone : Q 1 = 1)
    (hPleft : ∀ (n : N) g, P (n.val * g) = representationMatrix ρ n * P g)
    (hQleft : ∀ (n : N) g, Q (n.val * g) = representationMatrix ρ n * Q g)
    (hPcov : ∀ g n, MulAut.conj (P g) (representationMatrix ρ n) =
      representationMatrix ρ (conjugationAction N g n))
    (hQcov : ∀ g n, MulAut.conj (Q g) (representationMatrix ρ n) =
      representationMatrix ρ (conjugationAction N g n)) :
    ∃ c : G ⧸ N → ℂˣ, c 1 = 1 ∧
      ∀ g, P g = scalar (c (QuotientGroup.mk' N g)) * Q g := by
  have hex : ∀ g, ∃ a : ℂˣ, P g = scalar a * Q g := by
    intro g
    exact exists_scalar_of_conjugations_eq N ρ (P g) (Q g)
      (fun n => (hPcov g n).trans (hQcov g n).symm)
  choose a ha using hex
  let c : G ⧸ N → ℂˣ := fun q => a (InvariantCharacterIntertwiners.representative N q)
  have hcall (g : G) : P g = scalar (c (QuotientGroup.mk' N g)) * Q g := by
    let n := InvariantCharacterIntertwiners.normalPart N g
    let s := InvariantCharacterIntertwiners.representative N (QuotientGroup.mk' N g)
    have hns : n.val * s = g := InvariantCharacterIntertwiners.normalPart_factor N g
    calc
      P g = P (n.val * s) := congrArg P hns.symm
      _ = representationMatrix ρ n * P s := hPleft n s
      _ = representationMatrix ρ n * (scalar (a s) * Q s) := by rw [ha]
      _ = scalar (a s) * (representationMatrix ρ n * Q s) := by
        rw [← mul_assoc, ← (scalar_commute (a s) (representationMatrix ρ n)).eq,
          mul_assoc]
      _ = scalar (a s) * Q g := by rw [← hQleft, hns]
      _ = _ := rfl
  refine ⟨c, ?_, hcall⟩
  have h := hcall 1
  rw [hPone, hQone, map_one, mul_one] at h
  apply scalar_injective (ι := ι)
  simpa only [map_one] using h.symm

end Feit.ProjectiveMatrixDuality
