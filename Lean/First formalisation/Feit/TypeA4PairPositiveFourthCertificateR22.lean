import Feit.TypeA4PairPositiveFourthChunk00R22
import Feit.TypeA4PairPositiveFourthChunk01R22
import Feit.TypeA4PairPositiveFourthChunk02R22
import Feit.TypeA4PairPositiveFourthChunk03R22
import Feit.TypeA4PairPositiveFourthChunk04R22
import Feit.TypeA4PairPositiveFourthChunk05R22
import Feit.TypeA4PairPositiveFourthChunk06R22
import Feit.TypeA4PairPositiveFourthChunk07R22
import Feit.TypeA4PairPositiveFourthChunk08R22
import Feit.TypeA4PairPositiveFourthChunk09R22
import Feit.TypeA4PairPositiveFourthChunk10R22
import Feit.TypeA4PairPositiveFourthChunk11R22
import Feit.TypeA4PairPositiveFourthChunk12R22
import Feit.TypeA4PairPositiveFourthChunk13R22
import Feit.TypeA4PairPositiveFourthChunk14R22
import Feit.TypeA4PairPositiveFourthChunk15R22
import Feit.TypeA4PairPositiveFourthChunk16R22
import Feit.TypeA4PairPositiveFourthChunk17R22
import Feit.TypeA4PairPositiveFourthChunk18R22
import Feit.TypeA4PairPositiveFourthChunk19R22
import Feit.TypeA4PairPositiveFourthChunk20R22
import Feit.TypeA4PairPositiveFourthChunk21R22
import Feit.TypeA4PairPositiveFourthChunk22R22
import Feit.TypeA4PairPositiveFourthChunk23R22
import Feit.TypeA4PairPositiveFourthChunk24R22
import Feit.TypeA4PairPositiveFourthChunk25R22
import Feit.TypeA4PairPositiveFourthChunk26R22
import Feit.TypeA4PairPositiveFourthChunk27R22

/-! The original positive unit fourth power, through checked local
word moves and the actual transported-coroot accumulator. WORK only. -/
noncomputable section
namespace Feit.TypeA4PairPositiveFourthCertificateR22
open TypeA4PairTorusWordReductionR22
open TypeA4PairWordRootTransportR22 TypeA4PairQuarterTurnUnitR21
open TypeA4PairPositiveLiftUnitR21 TypeA4PairTorusMatricesR21

attribute [local instance] TypeA4PairIntegralRootMatricesR21.rootFintype

def halfCorrection : Coeff := ![-4, -4, 2, 2, 3, 2, 2, 2]

theorem initial_state : TypeA4PairPositiveFourthChunk00R22.start =
    (repeatWord positiveLiftWord 4, 0) := by decide +kernel

theorem terminal_state : TypeA4PairPositiveFourthChunk27R22.finish =
    ([], fun j => 2 * halfCorrection j) := by decide +kernel

theorem certificate_value (k : Type*) [CommRing k] :
    stateValue k TypeA4PairPositiveFourthChunk00R22.start =
      stateValue k TypeA4PairPositiveFourthChunk27R22.finish := by
  calc
    stateValue k TypeA4PairPositiveFourthChunk00R22.start = stateValue k TypeA4PairPositiveFourthChunk00R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk00R22.commands TypeA4PairPositiveFourthChunk00R22.start TypeA4PairPositiveFourthChunk00R22.finish TypeA4PairPositiveFourthChunk00R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk01R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk00R22.finish = TypeA4PairPositiveFourthChunk01R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk01R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk01R22.commands TypeA4PairPositiveFourthChunk01R22.start TypeA4PairPositiveFourthChunk01R22.finish TypeA4PairPositiveFourthChunk01R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk02R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk01R22.finish = TypeA4PairPositiveFourthChunk02R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk02R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk02R22.commands TypeA4PairPositiveFourthChunk02R22.start TypeA4PairPositiveFourthChunk02R22.finish TypeA4PairPositiveFourthChunk02R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk03R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk02R22.finish = TypeA4PairPositiveFourthChunk03R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk03R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk03R22.commands TypeA4PairPositiveFourthChunk03R22.start TypeA4PairPositiveFourthChunk03R22.finish TypeA4PairPositiveFourthChunk03R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk04R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk03R22.finish = TypeA4PairPositiveFourthChunk04R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk04R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk04R22.commands TypeA4PairPositiveFourthChunk04R22.start TypeA4PairPositiveFourthChunk04R22.finish TypeA4PairPositiveFourthChunk04R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk05R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk04R22.finish = TypeA4PairPositiveFourthChunk05R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk05R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk05R22.commands TypeA4PairPositiveFourthChunk05R22.start TypeA4PairPositiveFourthChunk05R22.finish TypeA4PairPositiveFourthChunk05R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk06R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk05R22.finish = TypeA4PairPositiveFourthChunk06R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk06R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk06R22.commands TypeA4PairPositiveFourthChunk06R22.start TypeA4PairPositiveFourthChunk06R22.finish TypeA4PairPositiveFourthChunk06R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk07R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk06R22.finish = TypeA4PairPositiveFourthChunk07R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk07R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk07R22.commands TypeA4PairPositiveFourthChunk07R22.start TypeA4PairPositiveFourthChunk07R22.finish TypeA4PairPositiveFourthChunk07R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk08R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk07R22.finish = TypeA4PairPositiveFourthChunk08R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk08R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk08R22.commands TypeA4PairPositiveFourthChunk08R22.start TypeA4PairPositiveFourthChunk08R22.finish TypeA4PairPositiveFourthChunk08R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk09R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk08R22.finish = TypeA4PairPositiveFourthChunk09R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk09R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk09R22.commands TypeA4PairPositiveFourthChunk09R22.start TypeA4PairPositiveFourthChunk09R22.finish TypeA4PairPositiveFourthChunk09R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk10R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk09R22.finish = TypeA4PairPositiveFourthChunk10R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk10R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk10R22.commands TypeA4PairPositiveFourthChunk10R22.start TypeA4PairPositiveFourthChunk10R22.finish TypeA4PairPositiveFourthChunk10R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk11R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk10R22.finish = TypeA4PairPositiveFourthChunk11R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk11R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk11R22.commands TypeA4PairPositiveFourthChunk11R22.start TypeA4PairPositiveFourthChunk11R22.finish TypeA4PairPositiveFourthChunk11R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk12R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk11R22.finish = TypeA4PairPositiveFourthChunk12R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk12R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk12R22.commands TypeA4PairPositiveFourthChunk12R22.start TypeA4PairPositiveFourthChunk12R22.finish TypeA4PairPositiveFourthChunk12R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk13R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk12R22.finish = TypeA4PairPositiveFourthChunk13R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk13R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk13R22.commands TypeA4PairPositiveFourthChunk13R22.start TypeA4PairPositiveFourthChunk13R22.finish TypeA4PairPositiveFourthChunk13R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk14R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk13R22.finish = TypeA4PairPositiveFourthChunk14R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk14R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk14R22.commands TypeA4PairPositiveFourthChunk14R22.start TypeA4PairPositiveFourthChunk14R22.finish TypeA4PairPositiveFourthChunk14R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk15R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk14R22.finish = TypeA4PairPositiveFourthChunk15R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk15R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk15R22.commands TypeA4PairPositiveFourthChunk15R22.start TypeA4PairPositiveFourthChunk15R22.finish TypeA4PairPositiveFourthChunk15R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk16R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk15R22.finish = TypeA4PairPositiveFourthChunk16R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk16R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk16R22.commands TypeA4PairPositiveFourthChunk16R22.start TypeA4PairPositiveFourthChunk16R22.finish TypeA4PairPositiveFourthChunk16R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk17R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk16R22.finish = TypeA4PairPositiveFourthChunk17R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk17R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk17R22.commands TypeA4PairPositiveFourthChunk17R22.start TypeA4PairPositiveFourthChunk17R22.finish TypeA4PairPositiveFourthChunk17R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk18R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk17R22.finish = TypeA4PairPositiveFourthChunk18R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk18R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk18R22.commands TypeA4PairPositiveFourthChunk18R22.start TypeA4PairPositiveFourthChunk18R22.finish TypeA4PairPositiveFourthChunk18R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk19R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk18R22.finish = TypeA4PairPositiveFourthChunk19R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk19R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk19R22.commands TypeA4PairPositiveFourthChunk19R22.start TypeA4PairPositiveFourthChunk19R22.finish TypeA4PairPositiveFourthChunk19R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk20R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk19R22.finish = TypeA4PairPositiveFourthChunk20R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk20R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk20R22.commands TypeA4PairPositiveFourthChunk20R22.start TypeA4PairPositiveFourthChunk20R22.finish TypeA4PairPositiveFourthChunk20R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk21R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk20R22.finish = TypeA4PairPositiveFourthChunk21R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk21R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk21R22.commands TypeA4PairPositiveFourthChunk21R22.start TypeA4PairPositiveFourthChunk21R22.finish TypeA4PairPositiveFourthChunk21R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk22R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk21R22.finish = TypeA4PairPositiveFourthChunk22R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk22R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk22R22.commands TypeA4PairPositiveFourthChunk22R22.start TypeA4PairPositiveFourthChunk22R22.finish TypeA4PairPositiveFourthChunk22R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk23R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk22R22.finish = TypeA4PairPositiveFourthChunk23R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk23R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk23R22.commands TypeA4PairPositiveFourthChunk23R22.start TypeA4PairPositiveFourthChunk23R22.finish TypeA4PairPositiveFourthChunk23R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk24R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk23R22.finish = TypeA4PairPositiveFourthChunk24R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk24R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk24R22.commands TypeA4PairPositiveFourthChunk24R22.start TypeA4PairPositiveFourthChunk24R22.finish TypeA4PairPositiveFourthChunk24R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk25R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk24R22.finish = TypeA4PairPositiveFourthChunk25R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk25R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk25R22.commands TypeA4PairPositiveFourthChunk25R22.start TypeA4PairPositiveFourthChunk25R22.finish TypeA4PairPositiveFourthChunk25R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk26R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk25R22.finish = TypeA4PairPositiveFourthChunk26R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk26R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk26R22.commands TypeA4PairPositiveFourthChunk26R22.start TypeA4PairPositiveFourthChunk26R22.finish TypeA4PairPositiveFourthChunk26R22.checked
    _ = stateValue k TypeA4PairPositiveFourthChunk27R22.start :=
      congrArg (stateValue k) (show TypeA4PairPositiveFourthChunk26R22.finish = TypeA4PairPositiveFourthChunk27R22.start from rfl)
    _ = stateValue k TypeA4PairPositiveFourthChunk27R22.finish :=
      run_sound k TypeA4PairPositiveFourthChunk27R22.commands TypeA4PairPositiveFourthChunk27R22.start TypeA4PairPositiveFourthChunk27R22.finish TypeA4PairPositiveFourthChunk27R22.checked

theorem positiveLiftUnit_pow_four (k : Type*) [CommRing k] :
    positiveLiftUnit k ^ 4 = 1 := by
  have h := certificate_value k
  rw [initial_state, terminal_state] at h
  simpa only [stateValue, signPoint_zero, signPoint_double, torusUnit_zero,
    wordUnit_nil, wordUnit_repeatWord, wordUnit_positiveLiftWord, mul_one, one_mul] using h

end Feit.TypeA4PairPositiveFourthCertificateR22
