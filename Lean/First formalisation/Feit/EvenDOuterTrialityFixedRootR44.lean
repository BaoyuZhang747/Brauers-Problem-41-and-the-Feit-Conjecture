import Feit.EvenDOuterTrialityRootCertificateR44

/-! The A1 case of ED4-O15 cannot have zero fixed-space norm: its selected
positive root is fixed. Applied to the exact finite D4 certificate, this
produces a regular integral fixed vector without assuming the desired
stable chamber. The original positive-root normalization and the precise
cocharacter/parabolic source identification remain explicit application
inputs, while the nonzero-norm implication is proved here. -/

set_option Elab.async false
namespace Feit.EvenDOuterTrialityFixedRootR44
open EvenDOuterTrialityRootCertificateR44
open scoped BigOperators

theorem norm_ne_zero_of_fixed (A : Mat) (v : Vec)
    (hv : v ≠ 0) (hfix : A.mulVec v = 2 • v) : normNumerator A ≠ 0 := by
  intro hzero
  have hnorm : (normNumerator A).mulVec v = 12 • v := by
    rw [normNumerator, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, hfix, Matrix.mulVec_smul, hfix]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    ring
  rw [hzero, Matrix.zero_mulVec] at hnorm
  apply hv
  ext i
  have hi := congrFun hnorm i
  simp only [Pi.zero_apply, Pi.smul_apply, nsmul_eq_mul] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left (by norm_num)

/-- A fixed positive A1 root (or any nonzero fixed vector) rules out the
zero-norm branch and yields the manuscript's regular invariant chamber ray. -/
theorem exists_regular_fixed_of_fixed_root
    (p : Fin 4 → Fin 4) (s : Fin 4 → Bool) (reverse : Bool)
    (hp : Function.Bijective p)
    (hs : (∏ j, EvenDTrialityA2CocharactersR43.sign (s j)) = 1)
    (hcube : outerNumerator p s reverse * outerNumerator p s reverse *
      outerNumerator p s reverse = 8 • (1 : Mat))
    (v : Vec) (hv : v ≠ 0)
    (hfix : (outerNumerator p s reverse).mulVec v = 2 • v) :
    ∃ k : Fin 4,
      (outerNumerator p s reverse).mulVec
          (regularWitness (outerNumerator p s reverse) k) =
        2 • regularWitness (outerNumerator p s reverse) k ∧
      ∀ (i j : Fin 4), i < j → ∀ (u w : Bool),
        EvenDTrialityA2CocharactersR43.pairing
          (EvenDTrialityA2CocharactersR43.root i j u w)
          (regularWitness (outerNumerator p s reverse) k) ≠ 0 := by
  exact exists_regular_fixed p s reverse hp hs hcube
    (norm_ne_zero_of_fixed _ v hv hfix)

end Feit.EvenDOuterTrialityFixedRootR44
