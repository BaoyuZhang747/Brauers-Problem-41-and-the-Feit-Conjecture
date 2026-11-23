import Feit.SourceLeviSkewUpperAssemblyR10

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.SourceLeviSkewUpperAssemblyR10.assemble_with_upper
#check @Feit.SourceLeviSkewUpperAssemblyR10.overFiniteLimits
#check @Feit.SourceLeviSkewUpperAssemblyR10.groupFiniteLimits
