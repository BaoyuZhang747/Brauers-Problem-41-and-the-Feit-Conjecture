import Feit.TwistedOperatorModules
import Feit.TwistedDegreeParity

/-!
# Degree consequences for literal projective operators

This is the representation-facing interface for the twisted-algebra part of
`parts/abelian_two_detector.tex`, lines 79–107. The underlying vector space
is unchanged by the constructed algebra action, so the dimension in these
statements is literally the original operator-space dimension.

The modular Clifford construction of the relevant operator systems and the
reduction multiplicity identity remain separate obligations.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open ProjectiveCochains ProjectiveObstruction

variable {P K M : Type*} [CommGroup P] [Fintype P] [DecidableEq P] [Field K]
variable [AddCommGroup M] [Module K M]
variable (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f)
variable (T : P → Module.End K M) (h1 : T 1 = 1)
variable (hT : ∀ x y, T x * T y = (f x y : K) • T (x * y))
variable (hirr : Nontrivial M ∧ ∀ S : Submodule K M,
  (∀ x m, m ∈ S → T x m ∈ S) → S = ⊥ ∨ S = ⊤)

include hf hn h1 hT hirr in
theorem projective_finrank_sq [IsAlgClosed K]
    (hchar : ¬ ringChar K ∣ Fintype.card P) :
    Module.finrank K M * Module.finrank K M = Nat.card (P ⧸ radical f hf) := by
  let := operatorModule f hf hn T h1 hT
  let := operatorModule_isScalarTower f hf hn T h1 hT
  let := (operatorModule_isSimple_iff f hf hn T h1 hT).mpr hirr
  exact simple_finrank_sq f hf hn M hchar

include hf hn h1 hT hirr in
theorem projective_finrank_is_two_power [IsAlgClosed K]
    (hP : IsPGroup 2 P) (hchar : ringChar K ≠ 2) :
    ∃ k : ℕ, Module.finrank K M = 2 ^ k := by
  let := operatorModule f hf hn T h1 hT
  let := operatorModule_isScalarTower f hf hn T h1 hT
  let := (operatorModule_isSimple_iff f hf hn T h1 hT).mpr hirr
  exact simple_finrank_is_two_power f hf hn M
    (char_not_dvd_card_of_two_group hP hchar) hP

include hf hn h1 hT hirr in
theorem projective_finrank_even_of_not_coboundary [IsAlgClosed K]
    (hP : IsPGroup 2 P) (hchar : ringChar K ≠ 2) (hobs : ¬ IsCoboundary f) :
    Even (Module.finrank K M) := by
  let := operatorModule f hf hn T h1 hT
  let := operatorModule_isScalarTower f hf hn T h1 hT
  let := (operatorModule_isSimple_iff f hf hn T h1 hT).mpr hirr
  exact simple_finrank_even_of_not_coboundary f hf hn M hP hchar hobs

include hf hn h1 hT hirr in
theorem isCoboundary_of_projective_finrank_odd [IsAlgClosed K]
    (hP : IsPGroup 2 P) (hchar : ringChar K ≠ 2) (hodd : Odd (Module.finrank K M)) :
    IsCoboundary f := by
  let := operatorModule f hf hn T h1 hT
  let := operatorModule_isScalarTower f hf hn T h1 hT
  let := (operatorModule_isSimple_iff f hf hn T h1 hT).mpr hirr
  exact isCoboundary_of_simple_finrank_odd f hf hn M hP hchar hodd

end Feit.TwistedGroupAlgebra
