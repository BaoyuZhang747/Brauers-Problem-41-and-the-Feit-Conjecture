import Feit.CharpolyInvariantSubmodule
import Mathlib.LinearAlgebra.Isomorphisms

/-!
Exact-sequence characteristic-polynomial factorization adapted from Baoyu
Zhang's ModularRep-Lean, commit 1623a626227f65670d035dbfa1170f07554ea2a8,
packages/ModularRep/ModularRep/BrauerCharacterExact.lean,
SHA256 118134c7b0e3a56a27560569565cea15e36789f83a4be20f00dbb63570d81c74.
Apache-2.0: licenses/ModularRep-APACHE-2.0.txt.
Original attribution: Lean companion to Baoyu Zhang (2026), On the inductive
blockwise Alperin weight condition for type B and type C.
Changes: extract the actual linear-map argument from categorical FDRep;
the exact maps and intertwining conditions are explicit.
-/

noncomputable section
namespace Feit

universe u
variable {k X V Y : Type u} [Field k]
  [AddCommGroup X] [Module k X] [FiniteDimensional k X]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]

theorem charpoly_eq_mul_of_exact
    (f : X →ₗ[k] V) (q : V →ₗ[k] Y)
    (hf : Function.Injective f) (hq : Function.Surjective q) (hexact : Function.Exact f q)
    (a : Module.End k X) (b : Module.End k V) (c : Module.End k Y)
    (hfcomm : ∀ x, f (a x) = b (f x)) (hqcomm : ∀ x, q (b x) = c (q x)) :
    b.charpoly = a.charpoly * c.charpoly := by
  have hker : LinearMap.ker q = LinearMap.range f := LinearMap.exact_iff.mp hexact
  let W := LinearMap.range f
  have hW : W ≤ W.comap b := by
    rintro _ ⟨x, rfl⟩
    exact ⟨a x, hfcomm x⟩
  let ef : X ≃ₗ[k] W := LinearEquiv.ofInjective f hf
  have hconjf : ef.conj a = b.restrict hW := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := ef.surjective y
    apply Subtype.ext
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact hfcomm x
  have hcharf : (b.restrict hW).charpoly = a.charpoly := by
    rw [← hconjf]
    exact LinearEquiv.charpoly_conj ef a
  let eqv : (V ⧸ W) ≃ₗ[k] Y :=
    (Submodule.quotEquivOfEq W (LinearMap.ker q) hker.symm).trans
      (q.quotKerEquivOfSurjective hq)
  have heqv_mk (x : V) : eqv (Submodule.Quotient.mk x) = q x := by simp [eqv]
  have heqv_intertwines (x : V ⧸ W) : eqv (W.mapQ W b hW x) = c (eqv x) := by
    induction x using Submodule.Quotient.induction_on with
    | _ x => simp [heqv_mk, hqcomm]
  have hconjq : eqv.conj (W.mapQ W b hW) = c := by
    apply LinearMap.ext
    intro x
    simpa [LinearEquiv.conj_apply_apply] using heqv_intertwines (eqv.symm x)
  have hcharq : (W.mapQ W b hW).charpoly = c.charpoly := by
    rw [← hconjq]
    exact (LinearEquiv.charpoly_conj eqv (W.mapQ W b hW)).symm
  rw [LinearMap.charpoly_eq_restrict_mul_mapQ W b hW, hcharf, hcharq]

end Feit
