import Feit.CyclicSquareAmbientR19
import Feit.CyclotomicSemilinearCommonReturnR22

/-! Attach the SAME original lower response to the square-stabilizer upper.
The lower group is the literal preimage of the original carrier under the
actual square inclusion. Its representation and semilinear map are unchanged
restrictions. Both returns use the restriction of the same original quotient
line. The upper representation is chosen before the coefficient automorphism;
its return law is supplied internally by OriginalSquareExtensions, never by
a cited source. Original properness/ordinary-character geometry is separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8FiveOriginalSquareCommonReturnR51
open CyclicAutomorphismAmbient
open CyclicSquareAmbientR19

variable {K G W : Type*} [Field K] [Group G]
  (phi : MulAut G) (H : Subgroup (Ambient phi))
  [AddCommGroup W] [Module K W]
  (Xi : Representation K H W)
  (gamma : K ≃+* K)

local instance : RingHomInvPair gamma.toRingHom gamma.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv gamma
local instance : RingHomInvPair gamma.symm.toRingHom gamma.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm gamma

variable (A : W ≃ₛₗ[gamma.toRingHom] W)
  (nu : Ambient phi ⧸ normal phi →* Kˣ)

theorem original_lower_return
    (hA : ∀ (h : H) x, A (Xi h x) =
      (nu (QuotientGroup.mk' (normal phi) (h : Ambient phi)) : K) • Xi h (A x)) :
    ∀ (h : H.comap (inclusion phi)) x,
      A ((Xi.comp ((inclusion phi).subgroupComap H)) h x) =
        (restrictedCharacter phi nu
          (QuotientGroup.mk' (normal (phi ^ 2)) (h : Ambient (phi ^ 2))) : K) •
          (Xi.comp ((inclusion phi).subgroupComap H)) h (A x) := by
  intro h x
  change A (Xi ((inclusion phi).subgroupComap H h) x) =
    (nu (quotientInclusion phi
      (QuotientGroup.mk' (normal (phi ^ 2)) (h : Ambient (phi ^ 2)))) : K) •
      Xi ((inclusion phi).subgroupComap H h) (A x)
  rw [quotientInclusion_mk]
  exact hA ((inclusion phi).subgroupComap H h) x

variable [Algebra K cyclotomicClosure] [FiniteDimensional K W]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (R : Representation K (Ambient (phi ^ 2)) V)

theorem original_square_common_return
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hcompat : ∀ c : K, sigma (algebraMap K cyclotomicClosure c) =
      algebraMap K cyclotomicClosure (gamma c))
    (T : V ≃ₛₗ[gamma.toRingHom] V)
    (hT : ∀ a x, T (R a x) =
      (restrictedCharacter phi nu (QuotientGroup.mk' (normal (phi ^ 2)) a) : K) •
        R a (T x))
    (hA : ∀ (h : H) x, A (Xi h x) =
      (nu (QuotientGroup.mk' (normal phi) (h : Ambient phi)) : K) • Xi h (A x)) :
    ∃ Q : CyclotomicCommonReturn (normal (phi ^ 2)) (H.comap (inclusion phi))
        (RepresentationHomBaseChangeR2.coordinates
          (IntegralReduction.baseChange (k := cyclotomicClosure) R))
        (RepresentationHomBaseChangeR2.coordinates
          (IntegralReduction.baseChange (k := cyclotomicClosure)
            (Xi.comp ((inclusion phi).subgroupComap H)))) sigma,
      Q.returnCharacter = CyclotomicSemilinearCommonReturnR22.mappedLine
        (normal (phi ^ 2)) (restrictedCharacter phi nu) := by
  let Q := CyclotomicSemilinearCommonReturnR22.baseChangeCommonReturn
    (normal (phi ^ 2)) (H.comap (inclusion phi)) R
    (Xi.comp ((inclusion phi).subgroupComap H)) gamma sigma hcompat
    (restrictedCharacter phi nu) T A hT
    (original_lower_return phi H Xi gamma A nu hA)
  exact ⟨Q, rfl⟩

end Feit.E8FiveOriginalSquareCommonReturnR51
