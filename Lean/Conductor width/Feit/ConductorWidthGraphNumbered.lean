import Feit.ConductorWidthGraphRepeated

/-! Exact reindexing of the actual edge cut code onto Fin n for the
primitive character construction. No edge or coordinate is dropped. -/

noncomputable section
namespace Feit.ConductorWidth.Graph
open Code

variable {V : Type*} [Fintype V] (G : SimpleGraph V)
local instance graphNumberedEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet

def numberedCutCode : Submodule F₂ (Fin (Fintype.card G.edgeSet) → F₂) :=
  repeated (cutCode G) (Fintype.equivFin G.edgeSet).symm

theorem numberedCutCode_fullSupport : FullSupport (numberedCutCode G) :=
  repeated_fullSupport (cutCode_fullSupport G) _

theorem numberedCutCode_coveringDimension :
    coveringDimension (numberedCutCode G) = Nat.clog 2 G.chromaticNumber.toNat :=
  repeated_cutCode_coveringDimension G _ (Fintype.equivFin G.edgeSet).symm.surjective

theorem numberedCutCode_finrank (hc : G.Connected) :
    Module.finrank F₂ (numberedCutCode G) = Fintype.card V - 1 :=
  repeated_cutCode_finrank G hc _ (Fintype.equivFin G.edgeSet).symm.surjective

end Feit.ConductorWidth.Graph
