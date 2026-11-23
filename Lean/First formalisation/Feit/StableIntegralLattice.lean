import Feit.IntegralReduction
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Actual finite spanning stable integral lattices

The orbit-span construction is adapted from Baoyu Zhang's ModularRep-Lean,
commit 1623a626227f65670d035dbfa1170f07554ea2a8:
packages/ModularRep/ModularRep/StableLattice.lean,
SHA256 447734deba7032c698367ae21ffdef57b78b8522650210775425d873208f9743.
The coefficient restriction is adapted from RepresentationScalarChange.lean,
SHA256 4391fe96c75ab254c45cd0741590f2c58b3c7caaa82f8398d6de6457f9c3f666.
The Apache-2.0 license is retained in licenses/ModularRep-APACHE-2.0.txt.
Original attribution: Lean companion to Baoyu Zhang (2026), On the inductive
blockwise Alperin weight condition for type B and type C.

Changes: a separate namespace and explicit finite-generation/spanning fields;
the actual reduction is the existing `IntegralReduction.baseChange`, with
restriction compatibility. No decomposition-map or lattice-independence
assumption is present. The construction needs no DVR hypothesis: that is a
separate hypothesis of the classical lattice-independence theorem.
-/

noncomputable section
namespace Feit

open Module
open scoped TensorProduct

variable (O : Type*) {K G V : Type*} [CommRing O] [CommRing K]
  [Algebra O K] [Group G] [AddCommGroup V]
  [Module O V] [Module K V] [IsScalarTower O K V]

/-- Restrict the coefficient ring without changing the actual group operators. -/
def restrictIntegralScalars (ρ : Representation K G V) : Representation O G V where
  toFun g := (ρ g).restrictScalars O
  map_one' := by ext v; change ρ 1 v = v; simp
  map_mul' g h := by
    ext v
    change ρ (g * h) v = ρ g (ρ h v)
    simp [← Module.End.mul_apply]

/-- A genuine lattice: an actual stable O-submodule, finite over O and spanning over K. -/
structure StableIntegralLattice (ρ : Representation K G V)
    extends Subrepresentation (restrictIntegralScalars O ρ) where
  fg : toSubrepresentation.toSubmodule.FG
  span_eq_top : Submodule.span K (toSubrepresentation.toSubmodule : Set V) = ⊤

namespace StableIntegralLattice

variable {O} (ρ : Representation K G V)

def orbitSpan (L : Submodule O V) : Submodule O V :=
  ⨆ g : G, L.map ((ρ g).restrictScalars O)

theorem le_orbitSpan (L : Submodule O V) : L ≤ orbitSpan ρ L := by
  refine le_iSup_of_le (1 : G) ?_
  intro v hv
  exact ⟨v, hv, by simp⟩

theorem orbitSpan_stable (L : Submodule O V) (h : G) :
    orbitSpan ρ L ≤ (orbitSpan ρ L).comap ((ρ h).restrictScalars O) := by
  unfold orbitSpan
  apply iSup_le
  intro g v hv
  change ρ h v ∈ ⨆ q : G, L.map ((ρ q).restrictScalars O)
  obtain ⟨w, hw, rfl⟩ := hv
  apply (le_iSup (fun q : G ↦ L.map ((ρ q).restrictScalars O)) (h * g))
  refine ⟨w, hw, ?_⟩
  simp [← Module.End.mul_apply]

theorem orbitSpan_fg [Finite G] (L : Submodule O V) (hL : L.FG) :
    (orbitSpan ρ L).FG := by
  unfold orbitSpan
  apply Submodule.fg_iSup
  intro g
  exact Submodule.FG.map (f := (ρ g).restrictScalars O) hL

theorem orbitSpan_spans (L : Submodule O V)
    (hL : Submodule.span K (L : Set V) = ⊤) :
    Submodule.span K (orbitSpan ρ L : Set V) = ⊤ := by
  apply top_unique
  rw [← hL]
  exact Submodule.span_mono (le_orbitSpan ρ L)

/-- The finite sum of all translates of a finite spanning submodule is a stable lattice. -/
def stableClosure [Finite G] (L : Submodule O V) (hfg : L.FG)
    (hspan : Submodule.span K (L : Set V) = ⊤) : StableIntegralLattice O ρ where
  toSubrepresentation :=
    { toSubmodule := orbitSpan ρ L
      apply_mem_toSubmodule := fun g _ hv ↦ orbitSpan_stable ρ L g hv }
  fg := orbitSpan_fg ρ L hfg
  span_eq_top := orbitSpan_spans ρ L hspan

/-- Start from the integral span of an actual finite basis and close under the finite group. -/
def ofBasis [Finite G] {ι : Type*} [Finite ι] (b : Basis ι K V) :
    StableIntegralLattice O ρ :=
  stableClosure ρ (Submodule.span O (Set.range b))
    (Submodule.fg_span (Set.toFinite (Set.range b))) (by
      apply top_unique
      rw [← b.span_eq]
      exact Submodule.span_mono Submodule.subset_span)

variable {ρ}

instance moduleFinite (L : StableIntegralLattice O ρ) :
    Module.Finite O L.toSubrepresentation.toSubmodule :=
  Module.Finite.iff_fg.mpr L.fg

def integralRepresentation (L : StableIntegralLattice O ρ) :
    Representation O G L.toSubrepresentation.toSubmodule :=
  L.toSubrepresentation.toRepresentation

@[simp] theorem integralRepresentation_apply (L : StableIntegralLattice O ρ)
    (g : G) (v : L.toSubrepresentation.toSubmodule) :
    L.integralRepresentation g v =
      ⟨ρ g v.1, L.toSubrepresentation.apply_mem_toSubmodule g v.2⟩ := rfl

variable (k : Type*) [CommRing k] [Algebra O k]

/-- Actual tensor reduction, using the same construction as the composition coefficient API. -/
def reduction (L : StableIntegralLattice O ρ) :
    Representation k G (k ⊗[O] L.toSubrepresentation.toSubmodule) :=
  IntegralReduction.baseChange L.integralRepresentation

@[simp] theorem reduction_tmul (L : StableIntegralLattice O ρ) (g : G)
    (a : k) (v : L.toSubrepresentation.toSubmodule) :
    L.reduction k g (a ⊗ₜ[O] v) = a ⊗ₜ[O] (L.integralRepresentation g v) := rfl

/-- Reduction is genuinely finite-dimensional when the residue ring is a field. -/
instance reduction_finite (L : StableIntegralLattice O ρ) :
    Module.Finite k (k ⊗[O] L.toSubrepresentation.toSubmodule) := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin
    (R := O) (M := L.toSubrepresentation.toSubmodule)
  rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
  refine ⟨n, fun i ↦ (1 : k) ⊗ₜ[O] s i, ?_⟩
  apply top_unique
  intro x hx
  clear hx
  induction x with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul a m =>
      have hm : m ∈ Submodule.span O (Set.range s) := by rw [hs]; trivial
      revert a
      induction hm using Submodule.span_induction with
      | mem m hm =>
          intro a
          obtain ⟨i, rfl⟩ := hm
          rw [TensorProduct.tmul_eq_smul_one_tmul]
          exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self i))
      | zero => intro a; simp
      | add x y hx hy ihx ihy =>
          intro a
          simpa [TensorProduct.tmul_add] using Submodule.add_mem _ (ihx a) (ihy a)
      | smul r m hm ih =>
          intro a
          rw [TensorProduct.tmul_smul]
          exact ih (r • a)

variable {k} {H : Type*} [Group H]

/-- The same lattice is stable after restriction along an actual group homomorphism. -/
def comp (L : StableIntegralLattice O ρ) (j : H →* G) :
    StableIntegralLattice O (ρ.comp j) where
  toSubrepresentation :=
    { toSubmodule := L.toSubrepresentation.toSubmodule
      apply_mem_toSubmodule := fun h _ hv ↦ L.toSubrepresentation.apply_mem_toSubmodule (j h) hv }
  fg := L.fg
  span_eq_top := L.span_eq_top

@[simp] theorem integralRepresentation_comp (L : StableIntegralLattice O ρ) (j : H →* G) :
    (L.comp j).integralRepresentation = L.integralRepresentation.comp j := rfl

@[simp] theorem reduction_comp (L : StableIntegralLattice O ρ) (j : H →* G) :
    (L.comp j).reduction k = (L.reduction k).comp j := rfl

end StableIntegralLattice

section Existence

variable {F : Type*} [Field F] [Algebra O F]
  [Module F V] [IsScalarTower O F V] [FiniteDimensional F V] [Finite G]

/-- Every finite-dimensional representation of a finite group has an actual stable lattice. -/
def stableIntegralLattice (ρ : Representation F G V) : StableIntegralLattice O ρ :=
  StableIntegralLattice.ofBasis ρ (Module.finBasis F V)

end Existence
end Feit
