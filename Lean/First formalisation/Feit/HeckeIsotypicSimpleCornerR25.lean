import Feit.MatrixComponentCharacterProjectorR19
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Matrix

/-! A literal constituent occurrence determines its canonical full isotypic
Hecke corner. Complex matrix splitting is derived from Maschke and the native
group-algebra endomorphism ring, not supplied as a hypothesis. The resulting
operator is the actual character projector and supports every occurrence map
of the same irreducible representation. No primitive or extension is chosen. -/

noncomputable section
namespace Feit.HeckeIsotypicSimpleCornerR25
open Representation RepresentationIdempotentCornerR2
open MatrixComponentRangeR14 IsotypicCharacterProjectorR2

variable {G V U H : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [Ring H] [Algebra ℂ H]
  (rho : Representation ℂ G V)
  (Phi : H ≃ₐ[ℂ] IntertwiningMap rho rho)
  (tau : Representation ℂ G U) [IsIrreducible tau]

/-- The corner is identified by its canonical character projector. Internal
splitting and the occurrence select a factor only to prove simplicity. -/
theorem exists_simple_corner_of_occurrence
    (f : IntertwiningMap tau rho) (hf : f ≠ 0) :
    ∃ (e : H) (he : IsIdempotentElem e),
      IsSimpleRing he.Corner ∧
      Phi e = intertwiner tau rho ∧
      ∀ (g : IntertwiningMap tau rho) x, Phi e (g x) = g x := by
  classical
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  letI : Module.Finite (MonoidAlgebra ℂ G) rho.asModule :=
    Module.Finite.of_restrictScalars_finite ℂ (MonoidAlgebra ℂ G) rho.asModule
  let F := IntertwiningMap.equivAlgEnd rho
  letI : FiniteDimensional ℂ (Module.End (MonoidAlgebra ℂ G) rho.asModule) :=
    FiniteDimensional.of_injective F.symm.toLinearMap F.symm.injective
  letI : IsSemisimpleRing (Module.End (MonoidAlgebra ℂ G) rho.asModule) :=
    IsSemisimpleRing.moduleEnd (MonoidAlgebra ℂ G) rho.asModule
  obtain ⟨n, d, hd, ⟨D⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ
      (Module.End (MonoidAlgebra ℂ G) rho.asModule)
  letI (i : Fin n) : NeZero (d i) := hd i
  let N : Fin n → Type := fun i => Fin (d i)
  let phi : StandardMatrixProductCornerR2.MatrixProduct (K := ℂ) N ≃ₐ[ℂ]
      IntertwiningMap rho rho := D.symm.trans F.symm
  let j0 : ∀ i, N i := fun _ => 0
  obtain ⟨k, hk⟩ :=
    MatrixProductConstituentEnumerationR2.exists_equivalent_range N rho phi j0 tau f hf
  have hprojector :=
    MatrixComponentCharacterProjectorR19.character_projector_eq_component
      N rho phi j0 tau k hk
  let p : IntertwiningMap rho rho := component N rho phi k 1
  have hp : IsIdempotentElem p := component_one_idempotent N rho phi k
  let e : H := Phi.symm p
  have he : IsIdempotentElem e := mapped_idempotent Phi.symm.toRingEquiv p hp
  let c : Matrix (N k) (N k) ℂ ≃+* he.Corner :=
    (matrixCorner N rho phi k).trans (cornerCongr Phi.symm.toRingEquiv p hp)
  have hs : IsSimpleRing he.Corner := IsSimpleRing.of_ringEquiv c inferInstance
  have hPhi : Phi e = intertwiner tau rho :=
    (Phi.apply_symm_apply p).trans hprojector.symm
  refine ⟨e, he, hs, hPhi, ?_⟩
  intro g x
  rw [hPhi]
  have hn := operator_natural tau tau rho g
  have ht : operator tau tau = 1 := by
    rw [operator_on_irreducible, if_pos ⟨Representation.Equiv.refl tau⟩]
  rw [ht] at hn
  exact LinearMap.congr_fun hn x

/-- Literal nonzero character pairing supplies the occurrence map internally;
the same canonical component supports that map and every other occurrence. -/
theorem exists_simple_corner_of_pairing
    (hocc : Feit.characterInnerProduct tau.character rho.character ≠ 0) :
    ∃ (e : H) (he : IsIdempotentElem e),
      IsSimpleRing he.Corner ∧
      Phi e = intertwiner tau rho ∧
      (∃ f : IntertwiningMap tau rho, f ≠ 0) ∧
      ∀ (f : IntertwiningMap tau rho) x, Phi e (f x) = f x := by
  obtain ⟨f, hf⟩ :=
    (Feit.characterInnerProduct_ne_zero_iff_nonzero_intertwiner tau rho).mp hocc
  obtain ⟨e, he, hs, hp, hsupport⟩ :=
    exists_simple_corner_of_occurrence rho Phi tau f hf
  exact ⟨e, he, hs, hp, ⟨f, hf⟩, hsupport⟩

end Feit.HeckeIsotypicSimpleCornerR25
