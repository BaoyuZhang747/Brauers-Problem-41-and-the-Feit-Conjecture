import Feit.GroupSchemeInnerEndR12
import Feit.GroupSchemeInnerCorrectionR12

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.GroupSchemeInnerEndR12.innerEnd_natural
#check @Feit.GroupSchemeInnerEndR12.innerEnd_test
#check @Feit.GroupSchemeInnerEndR12.innerEnd_point
#check @Feit.GroupSchemeInnerCorrectionR12.corrected_power
#check @Feit.GroupSchemeInnerCorrectionR12.corrected_return
#check @Feit.GroupSchemeInnerCorrectionR12.corrected_commute
#check @Feit.GroupSchemeInnerEndR12.innerEnd
