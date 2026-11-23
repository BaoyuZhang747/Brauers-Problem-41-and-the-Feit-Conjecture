import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block20 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk20R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 5, 6, 4, 5, 3, 2, 4, 3, 7, 6, 5, 4, 3, 1, 2, 3, 0, 2, 4, 3, 1, 5, 4, 6, 3, 5, 7, 6, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![13, -8, 6, 6, -11, 4, 5, 4])
def finish : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 5, 6, 4, 5, 3, 2, 7, 4, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 5, 3, 4, 6, 5, 7, 6, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![12, -8, 4, 9, -12, 4, 4, 5])
def commands : List Command :=
  [(.commute, 40), (.commute, 41), (.commute, 42), (.cancel, 43), (.commute, 36), (.commute, 37), (.commute, 38), (.commute, 39), (.commute, 40), (.commute, 41), (.cancel, 42), (.commute, 33), (.commute, 31), (.commute, 23), (.commute, 24), (.commute, 25), (.braid, 26), (.commute, 28), (.commute, 29), (.commute, 30), (.braid, 31), (.braid, 33), (.commute, 35), (.commute, 36), (.commute, 37), (.commute, 38), (.commute, 39), (.commute, 40), (.cancel, 41), (.commute, 34), (.commute, 32), (.commute, 22)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk20R22
