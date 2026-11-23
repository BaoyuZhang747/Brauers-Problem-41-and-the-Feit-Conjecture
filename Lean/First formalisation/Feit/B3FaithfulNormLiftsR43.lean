import Feit.FiniteTorusNormR3
import Feit.CyclicNormCandidate

/-!
The actual deduction in `b3_small_rank.tex`, lines 68--76: the cited norm
surjectivity on the connected torus gives lifts in the same ambient group.
The lift power, quotient and centralization clauses are proved rather than
assumed. The input norm-surjectivity statement is the precise Lang-theorem
consequence; this file does not rebuild Lang or spin-group structure.
-/

noncomputable section
namespace Feit.B3FaithfulNormLiftsR43

open FiniteTorusNormR3

variable {T A : Type*} [CommGroup T] [Group A]
  (psi : MulAut T) (iota : T →* A) (phi : A)
  (hF : ∀ t : T, phi * iota t = iota (psi t) * phi)

include hF in
/-- Compatibility with the same positive field operator at every iterate. -/
theorem field_power_mul (n : ℕ) (t : T) :
    phi ^ n * iota t = iota ((psi ^ n) t) * phi ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      phi ^ (n + 1) * iota t = phi * (phi ^ n * iota t) := by
        rw [pow_succ']; simp only [mul_assoc]
      _ = phi * (iota ((psi ^ n) t) * phi ^ n) := by rw [ih]
      _ = iota (psi ((psi ^ n) t)) * (phi * phi ^ n) := by
        rw [← mul_assoc, hF]; simp only [mul_assoc]
      _ = iota ((psi ^ (n + 1)) t) * phi ^ (n + 1) := by
        rw [pow_succ', MulAut.mul_apply, pow_succ']

include hF in
/-- The semidirect-product power uses exactly the embedded torus norm. -/
theorem lift_power (n : ℕ) (t : T) :
    (iota t * phi) ^ n = iota (normProduct psi n t) * phi ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (iota t * phi) ^ (n + 1) =
          (iota (normProduct psi n t) * phi ^ n) * (iota t * phi) := by
        rw [pow_succ, ih]
      _ = iota (normProduct psi n t) * (phi ^ n * iota t) * phi := by
        simp only [mul_assoc]
      _ = iota (normProduct psi n t) * (iota ((psi ^ n) t) * phi ^ n) * phi := by
        rw [field_power_mul psi iota phi hF]
      _ = iota (normProduct psi (n + 1) t) * phi ^ (n + 1) := by
        rw [normProduct_succ, map_mul, pow_succ]
        simp only [mul_assoc]

variable (N M : Subgroup A) [N.Normal]
  (hTN : ∀ t : T, iota t ∈ N)
  (hTM : ∀ t : T, iota t ∈ Subgroup.centralizer (M : Set A))
  (hphiM : phi ∈ Subgroup.centralizer (M : Set A))
  (f m : ℕ) (hphi : phi ^ f = 1)
  (d : T) (hd : psi d = d)
  (hNorm : ∀ t : T, psi t = t → ∃ g : T, normProduct psi f g = t)

include hF hTN hTM hphiM hphi hd hNorm in
/-- The actual connected-torus norm input supplies all three candidate lift
clauses simultaneously, on the same N,M,d,phi. No lift-power hypothesis is
smuggled into the source input. -/
theorem exists_lift (j : ℕ) :
    ∃ g : T,
      QuotientGroup.mk' N (iota g * phi) = QuotientGroup.mk' N phi ∧
      iota g * phi ∈ Subgroup.centralizer (M : Set A) ∧
      (iota g * phi) ^ f = iota d ^ (m * j) := by
  have hdj : psi (d ^ (m * j)) = d ^ (m * j) := by rw [map_pow, hd]
  obtain ⟨g, hg⟩ := hNorm (d ^ (m * j)) hdj
  refine ⟨g, ?_, (Subgroup.centralizer (M : Set A)).mul_mem (hTM g) hphiM, ?_⟩
  · have hn : QuotientGroup.mk' N (iota g) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hTN g)
    rw [map_mul, hn, one_mul]
  · rw [lift_power psi iota phi hF, hg, hphi, mul_one, map_pow]

end Feit.B3FaithfulNormLiftsR43
