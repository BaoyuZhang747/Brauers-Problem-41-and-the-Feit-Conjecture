import Feit.ModularCyclicMultiplicity
import Feit.OrdinaryTwistDeterminant

/-! A genuine nonzero normal Hom between actual irreducible representations
of a finite group with cyclic quotient produces an actual quotient twist.
The line is constructed from a common eigenvector in the existing quotient
Hom representation. No equivalence, twist classification or equality of
restriction packets is supplied as an input. -/

noncomputable section
namespace Feit.CyclicQuotientHomTwistR5
open Representation WreathTensor

section Eigenline
variable {K Q M : Type*} [Field K] [Group Q]
  [AddCommGroup M] [Module K M] (T : Representation K Q M)
  (v : M) (hv : v ≠ 0) (he : ∀ q : Q, ∃ c : K, T q v = c • v)

def eigenScalar (q : Q) : K := (he q).choose

theorem eigenScalar_spec (q : Q) : T q v = eigenScalar T v he q • v :=
  (he q).choose_spec

def eigenScalarHom : Q →* K where
  toFun := eigenScalar T v he
  map_one' := by
    apply smul_left_injective K hv
    change eigenScalar T v he 1 • v = (1 : K) • v
    rw [← eigenScalar_spec]
    simp only [map_one, Module.End.one_apply, one_smul]
  map_mul' q r := by
    apply smul_left_injective K hv
    change eigenScalar T v he (q * r) • v =
      (eigenScalar T v he q * eigenScalar T v he r) • v
    rw [← eigenScalar_spec, map_mul, Module.End.mul_apply,
      eigenScalar_spec T v he r, map_smul, eigenScalar_spec T v he q]
    simp only [smul_smul, mul_comm]

def eigenLine : Q →* Kˣ := (eigenScalarHom T v hv he).toHomUnits

theorem eigenLine_spec (q : Q) : T q v = (eigenLine T v hv he q : K) • v :=
  eigenScalar_spec T v he q

end Eigenline

section QuotientHom
variable {K G V W : Type*} [Field K] [IsAlgClosed K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  (R : Representation K G V) (S : Representation K G W)
  [IsIrreducible R] [IsIrreducible S]

theorem exists_quotient_twist_equiv
    (hHom : ∃ f : VirtualMultiplicity.Space N R S, f ≠ 0) :
    ∃ ell : G ⧸ N →* Kˣ,
      Nonempty (Equiv (scalarTwist (ell.comp (QuotientGroup.mk' N)) R) S) := by
  obtain ⟨f₀, hf₀⟩ := hHom
  let : Nontrivial (VirtualMultiplicity.Space N R S) := ⟨⟨f₀, 0, hf₀⟩⟩
  let T := VirtualMultiplicity.representation N R S
  obtain ⟨f, hf0, hf⟩ := ModularCyclicMultiplicity.exists_common_eigenvector T
  let ell := eigenLine T f hf0 hf
  have he (q : G ⧸ N) : T q f = (ell q : K) • f := eigenLine_spec T f hf0 hf q
  let k : IntertwiningMap (scalarTwist (ell.comp (QuotientGroup.mk' N)) R) S :=
    { toLinearMap := f.toLinearMap
      isIntertwining' g := by
        ext v
        have hh := congrArg (fun z : VirtualMultiplicity.Space N R S => z (R g v))
          (he (QuotientGroup.mk' N g))
        rw [VirtualMultiplicity.representation_mk] at hh
        simp only [R.inv_self_apply] at hh
        change S g (f v) = (ell (QuotientGroup.mk' N g) : K) • f (R g v) at hh
        change f ((ell (QuotientGroup.mk' N g) : K) • R g v) = S g (f v)
        rw [map_smul]
        exact hh.symm }
  have hk : k ≠ 0 := by
    intro hz
    apply hf0
    ext v
    exact congrArg (fun z : IntertwiningMap
      (scalarTwist (ell.comp (QuotientGroup.mk' N)) R) S => z v) hz
  let : IsIrreducible (scalarTwist (ell.comp (QuotientGroup.mk' N)) R) :=
    (scalarTwist_irreducible_iff _ _).mpr inferInstance
  exact ⟨ell, ⟨k.ofBijective ((IsIrreducible.bijective_or_eq_zero k).resolve_right hk)⟩⟩

end QuotientHom
end Feit.CyclicQuotientHomTwistR5
