import Feit.OrdinaryNoncyclicPacketMatchingR13

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section
#check @Feit.OrdinaryNoncyclicPacketMatchingR13.entry_invariant
#check @Feit.OrdinaryNoncyclicPacketMatchingR13.entry_cast
#check @Feit.OrdinaryNoncyclicPacketMatchingR13.entry_eq_indicator
#check @Feit.OrdinaryNoncyclicPacketMatchingR13.pairing_eq_indicator
#check @Feit.OrdinaryNoncyclicPacketMatchingR13.upperAction
#check @Feit.OrdinaryNoncyclicPacketMatchingR13.lowerAction
#check @Feit.OrdinaryNoncyclicPacketMatchingR13.matching
