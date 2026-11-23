import Feit.PrimeRegularPart
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.LinearMaps
import Mathlib.RepresentationTheory.Character

/-!
Adapted from Baoyu Zhang's ModularRep-Lean, commit
1623a626227f65670d035dbfa1170f07554ea2a8, under Apache-2.0.
Source: packages/ModularRep/ModularRep/ModularTraceRegularPart.lean
SHA256: c2116472e1cb4c37edc0b89f905af30d77f05b7b9795a09d4495e347745e1bbd
Changes: adapt imports and namespaces to Feit; preserve the proved algebraic statements.
The original license is retained in licenses/ModularRep-APACHE-2.0.txt.
Original attribution: the Lean companion to Baoyu Zhang (2026),
"On the inductive blockwise Alperin weight condition for type B and type C".
These adapted algebraic proofs introduce no external theorem assumptions.
-/

/-!
# Modular traces and prime regular parts

For a finite group representation over a field of characteristic `p`, the
trace of an element is the trace of its canonical `p`-regular part.  The
`p`-primary factor acts as a unipotent endomorphism.  Since it commutes with
the regular factor, its nilpotent part does not change the trace of their
product.

This is the characteristic-`p` trace calculation used in Navarro,
*Characters and Blocks of Finite Groups*, Lemma (2.4), printed p. 19.
-/

noncomputable section

namespace Representation

universe u v w

variable {k : Type u} {G : Type v} {V : Type w}
variable [Field k] [Group G] [Finite G]
variable [AddCommGroup V] [Module k V]
variable {p : ℕ} [CharP k p]

/-- In characteristic `p`, the character of a finite-order representation
depends only on the canonical `p`-regular part of the group element. -/
theorem character_eq_character_primeRegularPart
    (hp : p.Prime) (rho : Representation k G V) (g : G) :
    rho.character g =
      rho.character (Feit.primeRegularPart hp g) := by
  by_cases hV : Nontrivial V
  swap
  · let _ : Subsingleton V := not_nontrivial_iff_subsingleton.mp hV
    unfold character
    rw [show rho g = rho (Feit.primeRegularPart hp g) from
      Subsingleton.elim _ _]
  let _ : Nontrivial V := hV
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let _ : CharP (Module.End k V) p := Module.charP_end
    ⟨v, (Ideal.torsionOf_eq_bot_iff_of_noZeroSMulDivisors k v).2 hv⟩
  let P : Module.End k V :=
    rho (Feit.primePart hp g)
  let R : Module.End k V :=
    rho (Feit.primeRegularPart hp g)
  have hPR : Commute P R :=
    (Feit.commute_primePart_primeRegularPart hp g).map rho
  have hPpow : P ^ Feit.primaryOrderPart p g = 1 := by
    have hgroup := Feit.primePart_pow_primaryOrderPart hp g
    have hend := congrArg (fun x : G ↦ rho x) hgroup
    simpa [P] using hend
  have hnil : IsNilpotent (P - 1) := by
    refine ⟨Feit.primaryOrderPart p g, ?_⟩
    have hfresh := sub_pow_char_pow_of_commute p
      ((orderOf g).factorization p) (Commute.one_right P)
    rw [← Feit.primaryOrderPart] at hfresh
    rw [hPpow, one_pow, sub_self] at hfresh
    exact hfresh
  have htrace := LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent
    (R := k) (M := V) (1 : k) hPR.symm (by simpa using hnil)
  have hdecomp :
      Feit.primeRegularPart hp g * Feit.primePart hp g = g := by
    calc
      Feit.primeRegularPart hp g * Feit.primePart hp g =
          Feit.primePart hp g * Feit.primeRegularPart hp g :=
        (Feit.commute_primePart_primeRegularPart hp g).eq.symm
      _ = g := Feit.primePart_mul_primeRegularPart hp g
  calc
    rho.character g = rho.character
        (Feit.primeRegularPart hp g * Feit.primePart hp g) :=
      congrArg rho.character hdecomp.symm
    _ = rho.character (Feit.primeRegularPart hp g) := by
      rw [character, map_mul]
      simpa [P, R, Module.End.mul_eq_comp, character] using htrace

end Representation
