import Feit.ConductorWidthWeilOuterScalar
import Feit.ConductorWidthWeilSympSimilitude

/-! Exact scalar discrepancy in the full actual symplectic group:
conjugating the outer graph lift by a norm similitude multiplies it by
the explicitly constructed norm-one scalar matrix. -/

noncomputable section
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary

variable (q : ℕ) [Fact q.Prime]

theorem normSymp_outer (a : (ZMod q)ˣ) :
    normSymp q a (outerSymp q) =
      unitarySymp q (scalarHom q (outerScalar q a)) * outerSymp q := by
  apply sympAction_injective q
  rw [map_mul, sympAction_unitary, sympAction_outer]
  have he : sympAction q (normSymp q a (outerSymp q)) =
      normSimilitude q a * outerAutomorphism q * (normSimilitude q a)⁻¹ := by
    apply MulEquiv.ext
    intro h
    change sympAction q (normSymp q a (outerSymp q)) h =
      normSimilitude q a (outerAutomorphism q ((normSimilitude q a).symm h))
    have hh := normSimilitude_symp q a (outerSymp q) ((normSimilitude q a).symm h)
    simpa only [sympAction_outer, MulEquiv.apply_symm_apply] using hh.symm
  rw [he, normSimilitude_outer_conjugation]
  rfl

end Feit.ConductorWidthWeil
