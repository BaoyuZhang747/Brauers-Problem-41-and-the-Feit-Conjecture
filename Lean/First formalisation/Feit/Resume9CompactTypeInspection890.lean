import Feit.SourceSelectedMixedResidualR9

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.SourceSelectedMixedResidualR9.Linear.selected_residual
#check @Feit.SourceSelectedMixedResidualR9.Linear.exists_selected_residual
#check @Feit.SourceSelectedMixedResidualR9.Unitary.selected_residual
#check @Feit.SourceSelectedMixedResidualR9.Unitary.exists_selected_residual
#check @Feit.SourceSelectedMixedResidualR9.Linear.torusFintype
#check @Feit.SourceSelectedMixedResidualR9.Unitary.torusFintype
