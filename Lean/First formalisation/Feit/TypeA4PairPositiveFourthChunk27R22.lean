import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block27 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk27R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 5, 4, 3, 6, 5, 4, 7, 6, 1, 5, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![-3, 0, 4, 4, -2, 4, 5, 4])
def finish : State := ([], ![-8, -8, 4, 4, 6, 4, 4, 4])
def commands : List Command :=
  [(.commute, 11), (.cancel, 12), (.cancel, 11), (.commute, 8), (.commute, 9), (.cancel, 10), (.commute, 5), (.commute, 6), (.commute, 7), (.commute, 8), (.cancel, 9), (.commute, 2), (.commute, 3), (.commute, 4), (.commute, 5), (.commute, 6), (.commute, 7), (.cancel, 8), (.cancel, 7), (.commute, 5), (.cancel, 6), (.commute, 3), (.commute, 4), (.cancel, 5), (.commute, 1), (.commute, 2), (.commute, 3), (.cancel, 4), (.cancel, 3), (.cancel, 2), (.cancel, 1), (.cancel, 0)]

theorem checked : run commands start = some finish := by decide

end Feit.TypeA4PairPositiveFourthChunk27R22
