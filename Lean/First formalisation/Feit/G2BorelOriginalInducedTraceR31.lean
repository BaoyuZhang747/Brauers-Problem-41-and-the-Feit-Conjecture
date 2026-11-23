import Feit.G2QuadraticBorelInductionR31
import Feit.InductionTransport

/-! The product Mackey output is transported through the actual normal-group
and Borel-intersection equivalences to the SAME original Ind_B^S theta.
This identifies the representation used by the full Hecke algebra input. -/
noncomputable section
namespace Feit.G2BorelOriginalInducedTraceR31
open CyclicAutomorphismAmbient G2QuadraticBorelInductionR31

variable {S : Type*} [Group S] [Finite S] (phi : MulAut S) (B : Subgroup S)
  (rho : Subgroup.zpowers phi →* MulAut B)
  (hcov : ∀ e b, (rho e b : S) = e.val (b : S))

theorem normal_membership (g : S) :
    normalEquiv phi g ∈ (inducingSubgroup phi B rho hcov).subgroupOf (normal phi) ↔
      g ∈ B := by
  exact G2QuadraticBorelFullOuterR30.inclusion_range phi B rho hcov
    (SemidirectProduct.inl g)

theorem original_character [Fintype (Ambient phi)]
    (theta : B →* ℂˣ)
    (hgenerator : ∀ b, theta (rho (generatorAut phi) b) = theta b) (g : S) :
    (induced phi B rho hcov theta hgenerator).character (SemidirectProduct.inl g) =
      inducedCharacterFunction B (fun b => (theta b : ℂ)) g := by
  let L := (inducingSubgroup phi B rho hcov).subgroupOf (normal phi)
  let F : L → ℂ := fun c => (rangeCharacter phi B rho hcov theta hgenerator
    ⟨((c : normal phi) : Ambient phi), c.property⟩ : ℂ)
  have h := InductionTransport.induced (normalEquiv phi) B L
    (normal_membership phi B rho hcov) F g
  have hline : (fun b => F (InductionTransport.subgroupEquiv (normalEquiv phi) B L
      (normal_membership phi B rho hcov) b)) = fun b => (theta b : ℂ) := by
    funext b
    have he : InductionTransport.subgroupEquiv (normalEquiv phi) B L
        (normal_membership phi B rho hcov) b = normalIntersectionEquiv phi B rho hcov b := by
      apply Subtype.ext
      rfl
    rw [he]
    exact congrArg (fun z : ℂˣ => (z : ℂ))
      (intersection_character phi B rho hcov theta hgenerator b)
  rw [hline] at h
  exact (normal_character phi B rho hcov theta hgenerator (normalEquiv phi g)).trans h.symm

end Feit.G2BorelOriginalInducedTraceR31
