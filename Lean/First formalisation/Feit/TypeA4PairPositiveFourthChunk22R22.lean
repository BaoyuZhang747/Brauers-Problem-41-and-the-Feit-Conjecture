import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block22 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk22R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 5, 6, 4, 3, 2, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 6, 4, 5, 4, 7, 6, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![11, -8, 4, 10, -13, 4, 5, 4])
def finish : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 5, 4, 3, 2, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 5, 6, 7, 3, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![8, -5, 4, 10, -13, 4, 5, 4])
def commands : List Command :=
  [(.commute, 37), (.commute, 38), (.cancel, 39), (.commute, 36), (.commute, 34), (.commute, 17), (.commute, 18), (.commute, 19), (.braid, 20), (.commute, 22), (.commute, 23), (.commute, 24), (.commute, 25), (.commute, 26), (.commute, 27), (.commute, 28), (.commute, 29), (.commute, 30), (.commute, 31), (.commute, 32), (.commute, 33), (.braid, 34), (.braid, 36), (.cancel, 38), (.cancel, 37), (.cancel, 36), (.commute, 33), (.commute, 34), (.cancel, 35), (.commute, 31), (.commute, 32), (.commute, 33)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk22R22
