import Feit.InnerCorrectionPowerR12

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.InnerCorrectionPowerR12.power_transport
#check @Feit.InnerCorrectionPowerR12.corrected_power
#check @Feit.InnerCorrectionPowerR12.corrected_iterate
#check @Feit.InnerCorrectionPowerR12.correction_return
#check @Feit.InnerCorrectionPowerR12.exists_correction
#check @Feit.InnerCorrectionPowerR12.corrected
