import Feit.ConductorWidthDPAlignSimplex

noncomputable section
open scoped Classical
namespace Feit.ConductorWidth.DPAlignAudit

open Code

/-- The new generic cardinality assertion with the coordinate type and the
actual mapped subspace displayed at the public consumer boundary. -/
theorem literal_simplex_support_card (V : Type*) [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (D : Submodule (ZMod 2) V) :
    Nat.card {f : {f : Module.Dual (ZMod 2) V // f ≠ 0} |
      ∃ w : D.map (simplexMap V),
        (w : {f : Module.Dual (ZMod 2) V // f ≠ 0} → ZMod 2) f ≠ 0} =
      2 ^ Module.finrank (ZMod 2) V -
        2 ^ (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) D) :=
  simplex_image_support_card V D

end Feit.ConductorWidth.DPAlignAudit

#print axioms Feit.ConductorWidth.Code.mem_simplexSupport_iff
#print axioms Feit.ConductorWidth.Code.simplex_support_card
#print axioms Feit.ConductorWidth.Code.simplex_image_support_card
#print axioms Feit.ConductorWidth.Code.simplex_image_finrank
#print axioms Feit.ConductorWidth.DPAlignAudit.literal_simplex_support_card
set_option pp.all true in
#check Feit.ConductorWidth.DPAlignAudit.literal_simplex_support_card
