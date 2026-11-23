import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block09 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk09R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 1, 3, 4, 5, 6, 2, 7, 3, 1, 4, 3, 5, 4, 0, 2, 3, 1, 4, 3, 2, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![2, -10, 3, 2, -2, 2, 2, 15])
def finish : State := ([4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 1, 3, 4, 5, 6, 2, 3, 1, 4, 3, 5, 4, 0, 2, 3, 1, 4, 3, 2, 5, 4, 3, 6, 5, 4, 3, 2, 0, 1, 3, 1, 2, 3, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![4, -8, 1, 1, -1, 2, 2, 15])
def commands : List Command :=
  [(.commute, 31), (.commute, 32), (.commute, 33), (.commute, 34), (.commute, 35), (.commute, 36), (.commute, 37), (.commute, 38), (.commute, 39), (.commute, 40), (.commute, 41), (.commute, 42), (.commute, 43), (.commute, 44), (.commute, 45), (.commute, 46), (.cancel, 47), (.commute, 53), (.commute, 54), (.commute, 52), (.braid, 50), (.braid, 52), (.braid, 54), (.commute, 56), (.commute, 57), (.commute, 58), (.cancel, 59), (.cancel, 58), (.commute, 55), (.commute, 53), (.commute, 51), (.commute, 52)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk09R22
