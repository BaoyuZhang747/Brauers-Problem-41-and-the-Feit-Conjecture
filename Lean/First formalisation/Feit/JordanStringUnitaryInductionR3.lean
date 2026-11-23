import Feit.JordanStringUnitaryCharactersR3
import Feit.UnitaryStaircaseInductionR3
import Feit.InductionTransport

/-! Literal induced-character transport between the actual signed GU groups
under equal-string row reindexing. Both inducing characters are the already
constructed Heisenberg characters on their literal inclusion images. -/

noncomputable section
namespace Feit.JordanStringUnitaryInductionR3
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3
open JordanStringHermitianReindexR3 JordanStringUnitaryCharactersR3 UnitaryStaircaseInductionR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (lengths : S → ℕ) (lengths' : T → ℕ) (e : T ≃ S)
    (hlen : ∀ t, lengths' t = lengths (e t))

theorem inclusion_square (u : upper F K hquad lengths') :
    unitaryEquiv F K hquad lengths lengths' e hlen (guInclusion F K hquad lengths' u) =
      guInclusion F K hquad lengths (upperEquiv F K hquad lengths lengths' e hlen u) := rfl

theorem upper_mem_iff (g : GU F K hquad lengths') :
    unitaryEquiv F K hquad lengths lengths' e hlen g ∈ guUpper F K hquad lengths ↔
      g ∈ guUpper F K hquad lengths' := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(upperEquiv F K hquad lengths lengths' e hlen).symm u, ?_⟩
    apply (unitaryEquiv F K hquad lengths lengths' e hlen).injective
    rw [inclusion_square, MulEquiv.apply_symm_apply]
    exact hu
  · rintro ⟨u, rfl⟩
    exact ⟨upperEquiv F K hquad lengths lengths' e hlen u, rfl⟩

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem induced_transport (g : GU F K hquad lengths') :
    inducedCharacterFunction (guUpper F K hquad lengths) (guEta F K hquad lengths p)
        (unitaryEquiv F K hquad lengths lengths' e hlen g) =
      inducedCharacterFunction (guUpper F K hquad lengths') (guEta F K hquad lengths' p) g := by
  have h := InductionTransport.induced (unitaryEquiv F K hquad lengths lengths' e hlen)
    (guUpper F K hquad lengths') (guUpper F K hquad lengths)
    (upper_mem_iff F K hquad lengths lengths' e hlen) (guEta F K hquad lengths p) g
  have hh : (fun u => guEta F K hquad lengths p
      (InductionTransport.subgroupEquiv (unitaryEquiv F K hquad lengths lengths' e hlen)
        (guUpper F K hquad lengths') (guUpper F K hquad lengths)
        (upper_mem_iff F K hquad lengths lengths' e hlen) u)) =
      (guEta F K hquad lengths' p : guUpper F K hquad lengths' → ℂ) := by
    funext u
    obtain ⟨v, rfl⟩ := (EmbeddedHeisenbergInductionR3.upperEquiv
      (guInclusion F K hquad lengths') (guInclusion_injective F K hquad lengths')).surjective u
    change guEta F K hquad lengths p
        (EmbeddedHeisenbergInductionR3.upperEquiv (guInclusion F K hquad lengths)
          (guInclusion_injective F K hquad lengths)
          (upperEquiv F K hquad lengths lengths' e hlen v)) =
      guEta F K hquad lengths' p
        (EmbeddedHeisenbergInductionR3.upperEquiv (guInclusion F K hquad lengths')
          (guInclusion_injective F K hquad lengths') v)
    simp only [guEta, VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]
    exact eta_transport F K hquad lengths lengths' e hlen p v
  rw [hh] at h
  exact h.symm

end Feit.JordanStringUnitaryInductionR3
