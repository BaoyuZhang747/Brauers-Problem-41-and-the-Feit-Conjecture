import Feit.PrimeToRootConventionR4
import Feit.SignedComplexRootsR4

/-! Scalar-torus generators constructed from the source-given root
isomorphism itself. The faithful character is literally its restriction;
the generator maps to exp(2 pi i / (Q^d-1)), with signed denominator.
No arbitrary finite cyclic generator is identified with this convention. -/

noncomputable section
namespace Feit.SourceScalarTorusConventionR4
open FiniteTorusCharacterFourierR3 ScalarTorusNormDivisorsR3

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : PrimeToRootConventionR4.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : (Q : L) = 0)

omit ψ hφ φ in
include hQ in
theorem denominator_ne_zero (d : ℕ) (hd : 0 < d) : Q ^ d - 1 ≠ 0 := by
  intro h
  exact ScalarTorusCardinalityR3.order_cast_ne_zero L Q d hd hQ (by simp [h])

omit ψ hφ φ in
include hQ in
theorem order_pos (d : ℕ) (hd : 0 < d) : 0 < (Q ^ d - 1).natAbs :=
  Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (denominator_ne_zero L Q hQ d hd))

omit ψ hφ φ in
include hQ in
theorem order_coprime (d : ℕ) (hd : 0 < d) : (Q ^ d - 1).natAbs.Coprime p := by
  apply Nat.Coprime.symm
  apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
  intro hdiv
  exact ScalarTorusCardinalityR3.order_cast_ne_zero L Q d hd hQ
    ((CharP.cast_eq_zero_iff L p _).mpr hdiv)

def toTorsion (d : ℕ) (hd : 0 < d) :
    fixedTorus φ d →* CommGroup.torsion Lˣ :=
  (PrimeToRootConventionR4.rootsToTorsion L _ (order_pos L Q hQ d hd)).comp
    (ScalarTorusCardinalityR3.rootsEquiv L φ Q hφ d).toMonoidHom

@[simp] theorem toTorsion_val (d : ℕ) (hd : 0 < d) (x : fixedTorus φ d) :
    (toTorsion L φ Q hφ hQ d hd x).val = x.val := rfl

def character (d : ℕ) (hd : 0 < d) : fixedTorus φ d →* ℂˣ :=
  (PrimeToRootConventionR4.character L p ψ).comp (toTorsion L φ Q hφ hQ d hd)

omit [Fact p.Prime] [CharP L p] in
theorem character_injective (d : ℕ) (hd : 0 < d) :
    Function.Injective (character L p ψ φ Q hφ hQ d hd) := by
  intro x y h
  have ht := PrimeToRootConventionR4.character_injective L p ψ h
  exact Subtype.ext (congrArg (fun z : CommGroup.torsion Lˣ => z.val) ht)

def rootsEquiv (d : ℕ) (hd : 0 < d) :
    fixedTorus φ d ≃* rootsOfUnity (Q ^ d - 1).natAbs ℂ :=
  (ScalarTorusCardinalityR3.rootsEquiv L φ Q hφ d).trans
    (PrimeToRootConventionR4.rootsEquiv L p ψ _ (order_pos L Q hQ d hd)
      (order_coprime L p Q hQ d hd))

@[simp] theorem rootsEquiv_val (d : ℕ) (hd : 0 < d) (x : fixedTorus φ d) :
    (rootsEquiv L p ψ φ Q hφ hQ d hd x).val = character L p ψ φ Q hφ hQ d hd x := rfl

def generator (d : ℕ) (hd : 0 < d) : fixedTorus φ d :=
  (rootsEquiv L p ψ φ Q hφ hQ d hd).symm
    (SignedComplexRootsR4.rootElement _ (denominator_ne_zero L Q hQ d hd))

theorem character_generator (d : ℕ) (hd : 0 < d) :
    character L p ψ φ Q hφ hQ d hd (generator L p ψ φ Q hφ hQ d hd) =
      SignedComplexRootsR4.root (Q ^ d - 1) := by
  rw [← rootsEquiv_val]
  change ((rootsEquiv L p ψ φ Q hφ hQ d hd)
    ((rootsEquiv L p ψ φ Q hφ hQ d hd).symm _)).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem generator_generates (d : ℕ) (hd : 0 < d) :
    ∀ x, x ∈ Subgroup.zpowers (generator L p ψ φ Q hφ hQ d hd) :=
  ScalarTorusGeneratorsR3.generates_image
    (rootsEquiv L p ψ φ Q hφ hQ d hd).symm.toMonoidHom
    (rootsEquiv L p ψ φ Q hφ hQ d hd).symm.surjective _
    (SignedComplexRootsR4.rootElement_generates _ (denominator_ne_zero L Q hQ d hd))

theorem generator_order (d : ℕ) (hd : 0 < d) :
    orderOf (generator L p ψ φ Q hφ hQ d hd) = (Q ^ d - 1).natAbs := by
  rw [← orderOf_injective (character L p ψ φ Q hφ hQ d hd)
    (character_injective L p ψ φ Q hφ hQ d hd), character_generator]
  exact SignedComplexRootsR4.order _ (denominator_ne_zero L Q hQ d hd)

omit [Fact p.Prime] [CharP L p] in
theorem character_inclusion (M d : ℕ) (hM : 0 < M) (hd : 0 < d) (hdiv : d ∣ M)
    (a : fixedTorus φ d) :
    character L p ψ φ Q hφ hQ M hM (DivisorTorusPairingR4.inclusion φ d M hdiv a) =
      character L p ψ φ Q hφ hQ d hd a := rfl

omit [Fact p.Prime] [CharP L p] in
theorem character_norm (M d : ℕ) (hM : 0 < M) (hd : 0 < d) (hdiv : d ∣ M)
    (x : fixedTorus φ M) :
    character L p ψ φ Q hφ hQ d hd (normTo φ M d hdiv x) =
      character L p ψ φ Q hφ hQ M hM x ^ ((Q ^ M - 1) / (Q ^ d - 1)) := by
  change PrimeToRootConventionR4.character L p ψ (toTorsion L φ Q hφ hQ d hd
      (normTo φ M d hdiv x)) =
    (PrimeToRootConventionR4.character L p ψ (toTorsion L φ Q hφ hQ M hM x)) ^ _
  rw [← map_zpow]
  apply congrArg
  apply Subtype.ext
  exact ScalarTorusGeneratorsR3.normTo_zpow_quotient L φ Q hφ M d hd hdiv
    (sub_ne_zero.mp (denominator_ne_zero L Q hQ d hd)) x

theorem norm_generator (M d : ℕ) (hM : 0 < M) (hd : 0 < d) (hdiv : d ∣ M) :
    normTo φ M d hdiv (generator L p ψ φ Q hφ hQ M hM) =
      generator L p ψ φ Q hφ hQ d hd := by
  apply character_injective L p ψ φ Q hφ hQ d hd
  rw [character_norm L p ψ φ Q hφ hQ M d hM hd hdiv,
    character_generator, character_generator]
  apply SignedComplexRootsR4.root_zpow_quotient _ _
    (denominator_ne_zero L Q hQ M hM) (denominator_ne_zero L Q hQ d hd)
  obtain ⟨s, rfl⟩ := hdiv
  exact pow_one_sub_dvd_pow_mul_sub_one Q d s

end Feit.SourceScalarTorusConventionR4
