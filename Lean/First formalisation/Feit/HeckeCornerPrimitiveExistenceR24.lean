import Feit.RationalStandardPrimitiveR18
import Feit.HeckeLocalCornerCorrectionR18
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-! A primitive idempotent exists in the selected finite-dimensional simple
Hecke corner. The local matrix decomposition is derived internally, and the
choice depends on the original representation, realization and corner only.
No coefficient automorphism, global splitting or primitive-existence premise
is supplied. -/

noncomputable section
namespace Feit.HeckeCornerPrimitiveExistenceR24
open PrimitiveIdempotentR2 StandardMatrixProductCornerR2

variable (K A : Type*) [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
  [FiniteDimensional K A] [IsSimpleRing A]

include K in
theorem exists_primitive : ∃ p : A, IsPrimitive p := by
  classical
  obtain ⟨n, hn, ⟨f⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed K A
  letI : NeZero n := hn
  let c : MatrixProduct (K := K) (fun _ : Unit => Fin n) ≃+*
      Matrix (Fin n) (Fin n) K :=
    RingEquiv.piUnique (fun _ : Unit => Matrix (Fin n) (Fin n) K)
  have hp := RationalStandardPrimitiveR18.standard_primitive
    (K := K) (fun _ : Unit => Fin n) () (0 : Fin n)
  exact ⟨_, hp.mapRingEquiv (c.trans f.symm.toRingEquiv)⟩

variable {K} {G V H : Type*} [Group G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Ring H] [Algebra K H]
  (rho : Representation K G V)
  (Phi : H ≃ₐ[K] Representation.IntertwiningMap rho rho)
  (e : H) (he : IsIdempotentElem e) [IsSimpleRing he.Corner]

include Phi

/-- Choose within the SAME original corner, before any coefficient response. -/
theorem exists_corner_primitive : ∃ p : he.Corner, IsPrimitive p := by
  let R : Representation K G (LinearMap.range (Phi e).toLinearMap) :=
    HeckeLocalCornerCorrectionR18.localRepresentation rho Phi e
  let f := Representation.IntertwiningMap.equivAlgEnd R
  let c : he.Corner ≃+* Module.End (MonoidAlgebra K G) R.asModule :=
    (HeckeLocalCornerCorrectionR18.cornerAction rho Phi e he).trans f.toRingEquiv
  letI : FiniteDimensional K (Module.End (MonoidAlgebra K G) R.asModule) :=
    FiniteDimensional.of_injective f.symm.toLinearMap f.symm.injective
  letI : IsSimpleRing (Module.End (MonoidAlgebra K G) R.asModule) :=
    IsSimpleRing.of_ringEquiv c inferInstance
  obtain ⟨p, hp⟩ := exists_primitive K (Module.End (MonoidAlgebra K G) R.asModule)
  exact ⟨c.symm p, hp.mapRingEquiv c.symm⟩

end Feit.HeckeCornerPrimitiveExistenceR24
