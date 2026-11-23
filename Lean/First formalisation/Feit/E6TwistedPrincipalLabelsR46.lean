import Feit.E6OriginalSeriesExhaustionR44

/-! Native non-staircase twenty-label census, reusing the already checked
partition enumeration. Explicit logical implications avoid expanding the
concrete partition equivalence through a broad simplification tactic. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedOriginalSeriesCensusR46
open E6OriginalSeriesExhaustionR44 E6InvolutionPartitionExponentsR43

abbrev PrincipalLabel := {l : Label // l.1 ≠ diagramEquiv 5}

noncomputable instance principalLabelFintype : Fintype PrincipalLabel :=
  Fintype.ofFinite PrincipalLabel

theorem even_iff_nonstaircase (l : Label) :
    partitionExponent l.1 % 2 = 0 ↔ l.1 ≠ diagramEquiv 5 := by
  constructor
  · intro he hn
    have ho := (odd_exponent_iff l.1).mpr hn
    omega
  · intro hn
    have ho : partitionExponent l.1 % 2 ≠ 1 := by
      intro h
      exact hn ((odd_exponent_iff l.1).mp h)
    omega

theorem principal_label_card : Fintype.card PrincipalLabel = 20 := by
  classical
  let e : PrincipalLabel ≃ {l : Label // partitionExponent l.1 % 2 = 0} :=
    (Equiv.refl Label).subtypeEquiv (fun l => (even_iff_nonstaircase l).symm)
  exact (Fintype.card_congr e).trans even_label_card

end Feit.E6TwistedOriginalSeriesCensusR46
