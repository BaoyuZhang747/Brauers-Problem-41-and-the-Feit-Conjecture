import Feit.AlgebraicFiniteFieldUnitsR5
import Feit.SourceRankOneLatticePairingR5

/-! Literal whole-unit source conventions for an actual algebraic finite
field extension. The source-given psi remains explicit data. Its domain
is now the whole unit group, with the torsion adapter justified by the
finite simple subextension proof. -/

noncomputable section
namespace Feit.SourceFiniteFieldConventionR5

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

def unitsTorsionEquiv : Lˣ ≃* CommGroup.torsion Lˣ where
  toFun u := ⟨u, AlgebraicFiniteFieldUnitsR5.unit_isOfFinOrder F L u⟩
  invFun u := u.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := rfl

@[simp] theorem unitsTorsionEquiv_val (u : Lˣ) :
    (unitsTorsionEquiv F L u).val = u := rfl

variable (p : ℕ)

abbrev Convention := Lˣ ≃* PrimeToRootConventionR4.primeToRoots p ℂˣ

def torsionConvention (ψ : Convention L p) : PrimeToRootConventionR4.Convention L p :=
  (unitsTorsionEquiv F L).symm.trans ψ

@[simp] theorem torsionConvention_val (ψ : Convention L p) (u : CommGroup.torsion Lˣ) :
    (torsionConvention F L p ψ u).val = (ψ u.val).val := rfl

def rootsEquiv (ψ : Convention L p) (n : ℕ) (hn : 0 < n) (hnp : n.Coprime p) :
    rootsOfUnity n L ≃* rootsOfUnity n ℂ :=
  PrimeToRootConventionR4.rootsEquiv L p (torsionConvention F L p ψ) n hn hnp

@[simp] theorem rootsEquiv_val (ψ : Convention L p) (n : ℕ) (hn : 0 < n)
    (hnp : n.Coprime p) (u : rootsOfUnity n L) :
    (rootsEquiv F L p ψ n hn hnp u).val = (ψ u.val).val := rfl

variable [Fact p.Prime] [CharP L p]
  (ψ : Convention L p) (φ : MulAut Lˣ) (Q : ℤ)
  (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)

@[simp] theorem source_character_eq_psi (d : ℕ) (hd : 0 < d)
    (x : FiniteTorusCharacterFourierR3.fixedTorus φ d) :
    SourceScalarTorusConventionR4.character L p (torsionConvention F L p ψ)
      φ Q hφ hQ d hd x = (ψ x.val).val := rfl

theorem source_generator_psi (d : ℕ) (hd : 0 < d) :
    (ψ (SourceScalarTorusConventionR4.generator L p (torsionConvention F L p ψ)
      φ Q hφ hQ d hd).val).val = SignedComplexRootsR4.root (Q ^ d - 1) :=
  SourceScalarTorusConventionR4.character_generator L p (torsionConvention F L p ψ)
    φ Q hφ hQ d hd

theorem source_pairing_generator (d : ℕ) (hd : 0 < d)
    (s : FiniteTorusCharacterFourierR3.fixedTorus φ d) :
    SourceScalarTorusPairingR4.pairing L p (torsionConvention F L p ψ) φ Q hφ hQ d hd s
      (SourceScalarTorusConventionR4.generator L p (torsionConvention F L p ψ)
        φ Q hφ hQ d hd) = (ψ s.val).val :=
  SourceScalarTorusPairingR4.pairing_generator L p (torsionConvention F L p ψ)
    φ Q hφ hQ d hd s

theorem source_pairing_eq_psi_power (d : ℕ) (hd : 0 < d)
    (h : ℕ) (hh : 0 < h) (hdiv : (h : ℤ) ∣ Q ^ d - 1) (b : ℤ)
    (s : FiniteTorusCharacterFourierR3.fixedTorus φ d)
    (hs : ((ψ s.val).val : ℂ) =
      Complex.exp ((b : ℂ) * (2 * Real.pi * Complex.I / h)))
    (x : FiniteTorusCharacterFourierR3.fixedTorus φ d) :
    SourceScalarTorusPairingR4.pairing L p (torsionConvention F L p ψ) φ Q hφ hQ d hd s x =
      (ψ (x.val ^ (((Q ^ d - 1) / h) * b))).val :=
  SourceRankOneLatticePairingR5.pairing_eq_source_power_of_exponential L p
    (torsionConvention F L p ψ) φ Q hφ hQ d hd h hh hdiv b s hs x

end Feit.SourceFiniteFieldConventionR5
