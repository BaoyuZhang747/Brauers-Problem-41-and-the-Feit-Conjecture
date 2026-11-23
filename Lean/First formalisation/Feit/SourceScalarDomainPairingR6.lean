import Feit.FiniteTorusDomainActionR6
import Feit.SourceScalarDualOrbitsR5

/-! The same source psi pairing is self-adjoint for every actual endomorphism
of its cyclic scalar torus. In particular inverse domain pullback of a torus
character is the pairing of the inversely moved scalar parameter. No change
of psi or compatibility with a chosen complex automorphism is assumed. -/

noncomputable section
namespace Feit.SourceScalarDomainPairingR6
open FiniteTorusCharacterFourierR3 SourceScalarDeterminantBridgeR5
open SourceScalarTorusConventionR4 SourceScalarTorusPairingR4
open SourceFiniteFieldConventionR5 FiniteTorusDomainActionR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (d : ℕ) (hd : 0 < d)

theorem pairing_endomorphism (a : fixedTorus φ d →* fixedTorus φ d)
    (s x : fixedTorus φ d) :
    dualCharacter F L p ψ φ Q hφ hQ d hd (a s) x =
      dualCharacter F L p ψ φ Q hφ hQ d hd s (a x) := by
  let g := generator L p (torsionConvention F L p ψ) φ Q hφ hQ d hd
  have hg := generator_generates L p (torsionConvention F L p ψ) φ Q hφ hQ d hd
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg s)
  obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  obtain ⟨t,ht⟩ := Subgroup.mem_zpowers_iff.mp (hg (a g))
  change pairing L p (torsionConvention F L p ψ) φ Q hφ hQ d hd (a (g^i)) (g^j) =
    pairing L p (torsionConvention F L p ψ) φ Q hφ hQ d hd (g^i) (a (g^j))
  rw [map_zpow a, map_zpow a, ← ht, ← zpow_mul, ← zpow_mul]
  rw [pairing_exponents, pairing_exponents]
  congr 1
  ring

theorem dualCharacter_domain (a : MulAut Lˣ) (hc : Commute φ a)
    (s : fixedTorus φ d) :
    characterEquiv φ a hc ℂ d (dualCharacter F L p ψ φ Q hφ hQ d hd s) =
      dualCharacter F L p ψ φ Q hφ hQ d hd ((torusEquiv φ a hc d).symm s) := by
  apply MonoidHom.ext
  intro x
  exact (pairing_endomorphism F L p ψ φ Q hφ hQ d hd
    (torusEquiv φ a hc d).symm.toMonoidHom s x).symm

end Feit.SourceScalarDomainPairingR6
