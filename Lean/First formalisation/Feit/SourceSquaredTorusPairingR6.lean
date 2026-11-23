import Feit.SourceScalarDeterminantBridgeR5

/-! The same source psi identifies squared-Frobenius tori and their genuine
complex characters with the doubled-period original tori. The degree-one
outside pairing is then the original degree-one pairing after the actual
two-term norm x * phi(x). For phi(x)=x^(-q), this is x^(1-q).
This proves a scalar norm/character join, not a Harish-Chandra comparison. -/

noncomputable section
namespace Feit.SourceSquaredTorusPairingR6
open Function FiniteTorusCharacterFourierR3 ScalarTorusNormDivisorsR3
open SourceScalarDeterminantBridgeR5 SourceFiniteFieldConventionR5

section Tori
variable {T : Type*} [CommGroup T] (φ : MulAut T)

theorem square_periodic_iff (d : ℕ) (x : T) :
    IsPeriodicPt (φ ^ 2 : MulAut T) d x ↔ IsPeriodicPt φ (2*d) x := by
  change ((φ ^ 2 : MulAut T)^[d] x = x) ↔ (φ^[2*d] x = x)
  simp only [← aut_pow_apply, ← pow_mul]

/-- Literal identity on the actual units, with only periodicity reinterpreted. -/
def squareEquiv (d : ℕ) : fixedTorus (φ ^ 2) d ≃* fixedTorus φ (2*d) where
  toFun x := ⟨x.val, (square_periodic_iff φ d x.val).mp x.property⟩
  invFun x := ⟨x.val, (square_periodic_iff φ d x.val).mpr x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := rfl

@[simp] theorem squareEquiv_val (d : ℕ) (x : fixedTorus (φ ^ 2) d) :
    (squareEquiv φ d x).val = x.val := rfl

def fixedInSquare : fixedTorus φ 1 →* fixedTorus (φ ^ 2) 1 :=
  (squareEquiv φ 1).symm.toMonoidHom.comp
    (DivisorTorusPairingR4.inclusion φ 1 2 (one_dvd 2))

@[simp] theorem fixedInSquare_val (c : fixedTorus φ 1) :
    (fixedInSquare φ c).val = c.val := rfl

def squareNorm : fixedTorus (φ ^ 2) 1 →* fixedTorus φ 1 :=
  (normTo φ 2 1 (one_dvd 2)).comp (squareEquiv φ 1).toMonoidHom

theorem squareNorm_val (x : fixedTorus (φ ^ 2) 1) :
    (squareNorm φ x).val = x.val * φ x.val := by
  change FiniteTorusNormR3.normProduct (φ ^ 1) (2/1) x.val = _
  simp [FiniteTorusNormR3.normProduct_succ, FiniteTorusNormR3.normProduct_zero]

end Tori

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)

include hφ in
theorem square_power (x : Lˣ) : (φ ^ 2) x = x ^ (Q ^ 2) := by
  rw [pow_two, MulAut.mul_apply, hφ, hφ, ← zpow_mul, pow_two]

include hQ in
theorem square_cast_zero : ((Q ^ 2 : ℤ) : L) = 0 := by
  simp [hQ]

theorem square_generator (d : ℕ) (hd : 0 < d) :
    squareEquiv φ d
      (SourceScalarTorusConventionR4.generator L p (torsionConvention F L p ψ)
        (φ ^ 2) (Q ^ 2) (square_power L φ Q hφ) (square_cast_zero L Q hQ) d hd) =
    SourceScalarTorusConventionR4.generator L p (torsionConvention F L p ψ)
      φ Q hφ hQ (2*d) (by omega) := by
  apply Subtype.ext
  apply ψ.injective
  apply Subtype.ext
  change (ψ (SourceScalarTorusConventionR4.generator L p (torsionConvention F L p ψ)
      (φ ^ 2) (Q ^ 2) (square_power L φ Q hφ) (square_cast_zero L Q hQ) d hd).val).val = _
  rw [source_generator_psi, source_generator_psi, ← pow_mul]

theorem dualCharacter_square (d : ℕ) (hd : 0 < d) (a : fixedTorus (φ ^ 2) d) :
    (dualCharacter F L p ψ φ Q hφ hQ (2*d) (by omega) (squareEquiv φ d a)).comp
        (squareEquiv φ d).toMonoidHom =
      dualCharacter F L p ψ (φ ^ 2) (Q ^ 2)
        (square_power L φ Q hφ) (square_cast_zero L Q hQ) d hd a := by
  apply (MonoidHom.eq_iff_eq_on_generator
    (SourceScalarTorusConventionR4.generator_generates L p (torsionConvention F L p ψ)
      (φ ^ 2) (Q ^ 2) (square_power L φ Q hφ) (square_cast_zero L Q hQ) d hd) _ _).mpr
  change SourceScalarTorusPairingR4.pairing L p (torsionConvention F L p ψ)
      φ Q hφ hQ (2*d) _ (squareEquiv φ d a)
      (squareEquiv φ d (SourceScalarTorusConventionR4.generator L p (torsionConvention F L p ψ)
        (φ ^ 2) (Q ^ 2) (square_power L φ Q hφ) (square_cast_zero L Q hQ) d hd)) = _
  rw [square_generator F L p ψ φ Q hφ hQ d hd]
  change SourceScalarTorusPairingR4.pairing L p (torsionConvention F L p ψ)
      φ Q hφ hQ (2*d) _ (squareEquiv φ d a) _ =
    SourceScalarTorusPairingR4.pairing L p (torsionConvention F L p ψ)
      (φ ^ 2) (Q ^ 2) (square_power L φ Q hφ) (square_cast_zero L Q hQ) d hd a _
  rw [SourceScalarTorusPairingR4.pairing_generator,
      SourceScalarTorusPairingR4.pairing_generator]
  rfl

theorem degree_one_pairing_norm (c : fixedTorus φ 1) :
    dualCharacter F L p ψ (φ ^ 2) (Q ^ 2)
        (square_power L φ Q hφ) (square_cast_zero L Q hQ) 1 Nat.one_pos
        (fixedInSquare φ c) =
      (dualCharacter F L p ψ φ Q hφ hQ 1 Nat.one_pos c).comp (squareNorm φ) := by
  apply MonoidHom.ext
  intro x
  have ht := DFunLike.congr_fun
    (dualCharacter_square F L p ψ φ Q hφ hQ 1 Nat.one_pos (fixedInSquare φ c)) x
  rw [← ht]
  change SourceScalarTorusPairingR4.pairing L p (torsionConvention F L p ψ)
      φ Q hφ hQ 2 _ (DivisorTorusPairingR4.inclusion φ 1 2 (one_dvd 2) c)
      (squareEquiv φ 1 x) =
    SourceScalarTorusPairingR4.pairing L p (torsionConvention F L p ψ)
      φ Q hφ hQ 1 _ c (normTo φ 2 1 (one_dvd 2) (squareEquiv φ 1 x))
  exact DFunLike.congr_fun (SourceScalarTorusPairingR4.norm_compat L p
    (torsionConvention F L p ψ) φ Q hφ hQ 2 1 (by decide) Nat.one_pos
    (one_dvd 2) c) (squareEquiv φ 1 x)

include hφ in
theorem squareNorm_zpow (x : fixedTorus (φ ^ 2) 1) :
    (squareNorm φ x).val = x.val ^ (1 + Q) := by
  rw [squareNorm_val, hφ, zpow_add, zpow_one]

/-- The base finite field only proves torsion. The actual same-psi pairing
is independent of that proof, so the quadratic outside field is allowed. -/
theorem dualCharacter_baseField
    (B : Type*) [Field B] [Finite B] [Algebra B L] [Algebra.IsAlgebraic B L]
    (d : ℕ) (hd : 0 < d) :
    dualCharacter F L p ψ φ Q hφ hQ d hd =
      dualCharacter B L p ψ φ Q hφ hQ d hd := by
  unfold dualCharacter
  congr 1

end Feit.SourceSquaredTorusPairingR6
