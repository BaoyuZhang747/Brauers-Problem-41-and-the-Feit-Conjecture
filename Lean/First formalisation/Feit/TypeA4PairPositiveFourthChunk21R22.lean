import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block21 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk21R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 5, 6, 4, 5, 3, 2, 7, 4, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 5, 3, 4, 6, 5, 7, 6, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![12, -8, 4, 9, -12, 4, 4, 5])
def finish : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 5, 6, 4, 3, 2, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 6, 4, 5, 4, 7, 6, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![11, -8, 4, 10, -13, 4, 5, 4])
def commands : List Command :=
  [(.commute, 23), (.braid, 24), (.commute, 26), (.commute, 27), (.commute, 28), (.commute, 29), (.commute, 30), (.commute, 31), (.braid, 32), (.braid, 34), (.commute, 36), (.commute, 37), (.commute, 38), (.commute, 39), (.cancel, 40), (.commute, 35), (.commute, 33), (.commute, 19), (.commute, 20), (.commute, 21), (.braid, 22), (.commute, 24), (.commute, 25), (.commute, 26), (.commute, 27), (.commute, 28), (.commute, 29), (.commute, 30), (.commute, 31), (.commute, 32), (.braid, 33), (.braid, 35)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk21R22
