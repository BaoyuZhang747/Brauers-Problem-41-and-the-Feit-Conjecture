import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block26 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk26R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 7, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 4, 7, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![4, 4, 5, 4, -10, 5, 4, 4])
def finish : State := ([4, 3, 2, 5, 4, 3, 6, 5, 4, 7, 6, 1, 5, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![-3, 0, 4, 4, -2, 4, 5, 4])
def commands : List Command :=
  [(.commute, 24), (.cancel, 25), (.cancel, 24), (.cancel, 23), (.cancel, 22), (.cancel, 21), (.cancel, 20), (.commute, 18), (.cancel, 19), (.cancel, 18), (.commute, 12), (.commute, 13), (.commute, 14), (.commute, 15), (.commute, 16), (.cancel, 17), (.cancel, 16), (.commute, 11), (.commute, 12), (.commute, 13), (.commute, 14), (.cancel, 15), (.cancel, 14), (.commute, 10), (.commute, 11), (.commute, 12), (.cancel, 13), (.commute, 6), (.commute, 7), (.commute, 8), (.commute, 9), (.commute, 10)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk26R22
