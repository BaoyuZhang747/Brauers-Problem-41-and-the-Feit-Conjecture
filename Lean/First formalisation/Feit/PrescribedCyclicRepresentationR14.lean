import Feit.ModularCyclicExtension
import Feit.WreathTensorReturns

/-! A cyclic extension with the prescribed generator operator. The actual
quotient power element is retained; no scalar root or new intertwiner is chosen.
The same quotient line and semilinear comparison extend from the subgroup and
the prescribed generator to every element. -/

noncomputable section
namespace Feit.PrescribedCyclicRepresentationR14

open CyclicQuotientActionExtension

variable {K A V : Type*} [Field K] [Group A] [AddCommGroup V] [Module K V]
  (N : Subgroup A) [N.Normal] (a : A)
  (ρ : Representation K N V) (C : (Module.End K V)ˣ)
  (hC : ∀ n, C.val * ρ n * C.inv = ρ (conjugationAction N a n))

include hC in
theorem generator_conjugation :
    ρ.asGroupHom.comp (conjugationAction N a).toMonoidHom =
      (MulAut.conj C).toMonoidHom.comp ρ.asGroupHom := by
  apply MonoidHom.ext
  intro n
  apply Units.ext
  change ρ (conjugationAction N a n) = C.val * ρ n * C.inv
  exact (hC n).symm

variable (hgen : Subgroup.zpowers (QuotientGroup.mk' N a) = ⊤)
  (hpower : C ^ orderOf (QuotientGroup.mk' N a) = ρ.asGroupHom (powerElement N a))

def representation : Representation K A V :=
  (Units.coeHom (Module.End K V)).comp
    (extend N a ρ.asGroupHom C (generator_conjugation N a ρ C hC) hgen hpower)

theorem representation_subgroup (n : N) :
    representation N a ρ C hC hgen hpower (n : A) = ρ n := by
  change (extend N a ρ.asGroupHom C (generator_conjugation N a ρ C hC)
    hgen hpower (n : A)).val = ρ n
  rw [extend_subgroup]
  rfl

theorem representation_generator :
    representation N a ρ C hC hgen hpower a = C.val := by
  change (extend N a ρ.asGroupHom C (generator_conjugation N a ρ C hC)
    hgen hpower a).val = C.val
  rw [extend_generator]

theorem representation_restrict :
    (representation N a ρ C hC hgen hpower).comp N.subtype = ρ := by
  apply MonoidHom.ext
  exact representation_subgroup N a ρ C hC hgen hpower

theorem representation_irreducible [Representation.IsIrreducible ρ] :
    Representation.IsIrreducible (representation N a ρ C hC hgen hpower) := by
  letI : Representation.IsIrreducible
      ((representation N a ρ C hC hgen hpower).comp N.subtype) :=
    (representation_restrict N a ρ C hC hgen hpower).symm ▸ inferInstance
  exact ModularCyclicExtension.irreducible_of_restriction N _

section Return
variable (σ : K ≃+* K)

local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

variable (S : V ≃ₛₗ[σ.toRingHom] V) (ν : A ⧸ N →* Kˣ)

include hgen in
/-- The prescribed quotient line is unchanged on the whole extension. -/
theorem semilinear_return_of_generator (R : Representation K A V)
    (hN : ∀ n : N, ∀ x, S (R (n : A) x) = R (n : A) (S x))
    (ha : ∀ x, S (R a x) = (ν (QuotientGroup.mk' N a) : K) • R a (S x))
    (g : A) (x : V) :
    S (R g x) = (ν (QuotientGroup.mk' N g) : K) • R g (S x) := by
  let f : A →* (Module.End K V)ˣ :=
    (Units.map S.conjRingEquiv.toMonoidHom).comp R.asGroupHom
  let t : A →* (Module.End K V)ˣ :=
    (WreathTensor.scalarTwist (ν.comp (QuotientGroup.mk' N)) R).asGroupHom
  have he : f = t := by
    apply CyclicQuotientActionExtension.hom_ext N a hgen
    · apply MonoidHom.ext
      intro n
      apply Units.ext
      apply LinearMap.ext
      intro y
      change S (R (n : A) (S.symm y)) =
        (ν (QuotientGroup.mk' N (n : A)) : K) • R (n : A) y
      have hqn : QuotientGroup.mk' N (n : A) = 1 :=
        (QuotientGroup.eq_one_iff (n : A)).mpr n.property
      rw [hN, S.apply_symm_apply, hqn, map_one, Units.val_one, one_smul]
    · apply Units.ext
      apply LinearMap.ext
      intro y
      change S (R a (S.symm y)) = (ν (QuotientGroup.mk' N a) : K) • R a y
      rw [ha, S.apply_symm_apply]
  have hv := LinearMap.congr_fun (congrArg Units.val (DFunLike.congr_fun he g)) (S x)
  change S (R g (S.symm (S x))) = (ν (QuotientGroup.mk' N g) : K) • R g (S x) at hv
  simpa only [S.symm_apply_apply] using hv

theorem representation_semilinear_return
    (hρ : ∀ n x, S (ρ n x) = ρ n (S x))
    (hCS : ∀ x, S (C.val x) = (ν (QuotientGroup.mk' N a) : K) • C.val (S x))
    (g : A) (x : V) :
    S (representation N a ρ C hC hgen hpower g x) =
      (ν (QuotientGroup.mk' N g) : K) • representation N a ρ C hC hgen hpower g (S x) := by
  apply semilinear_return_of_generator N a hgen σ S ν
    (representation N a ρ C hC hgen hpower) _ _ g x
  · intro n y
    simpa only [representation_subgroup] using hρ n y
  · intro y
    simpa only [representation_generator] using hCS y
end Return

end Feit.PrescribedCyclicRepresentationR14
