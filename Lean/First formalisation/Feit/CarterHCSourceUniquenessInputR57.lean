import Feit.CarterAssociatedSourceSupportInputR28
import Feit.CharacterFieldMultiplicityR12

/-! Precise published cuspidal-support uniqueness, GM2020 Corollary3.1.17.
This is an INPUT for the actual split finite reductive datum, not an axiom
or constructed inhabitant. Both supported Levi subgroups, both irreducible
cuspidal sources, and the SAME constituent of their literal HC inductions
are explicit. The conclusion forgets the character part of pair conjugacy.
Actual finite-reductive interpretation and agreement of the fixed-vector
cuspidality/induction conventions with GM remain application obligations.
No E7 label, field, extension, prescribed character or matched conclusion
is part of this generic established-background input. -/
noncomputable section
set_option Elab.async false
namespace Feit.CarterHCSourceUniquenessInputR57
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G : Type} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : StandardLeviSplits C)

/-- Published support uniqueness, restricted only to finite coordinate models.
An inhabitant must be supplied by its actual reductive-group interpretation. -/
def SupportUniquenessInput : Prop :=
  ∀ (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (d e : ℕ) (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (tau : Representation ℂ (C.levi K) (Fin e → ℂ)),
    IsIrreducible rho → Cuspidal C J rho →
    IsIrreducible tau → Cuspidal C K tau →
    ∀ chi : Irr G,
      Feit.characterInnerProduct
        (Representation.ind (C.parabolic b J).subtype
          (standardInflated C hgeo J hJ rho)).character (chi : G → ℂ) ≠ 0 →
      Feit.characterInnerProduct
        (Representation.ind (C.parabolic b K).subtype
          (standardInflated C hgeo K hK tau)).character (chi : G → ℂ) ≠ 0 →
      ∃ g : G, C.conjugate g (C.levi J) = C.levi K

end Feit.CarterHCSourceUniquenessInputR57
