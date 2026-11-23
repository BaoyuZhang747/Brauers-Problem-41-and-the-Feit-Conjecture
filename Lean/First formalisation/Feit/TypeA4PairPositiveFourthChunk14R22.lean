import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block14 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk14R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 0, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 2, 3, 4, 5, 6, 4, 3, 4, 2, 5, 4, 3, 1, 3, 2, 4, 5, 3, 4, 0, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![9, -6, 4, 4, -12, 6, 3, 10])
def finish : State := ([4, 3, 2, 0, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 2, 3, 5, 4, 3, 5, 2, 6, 5, 4, 3, 1, 3, 2, 4, 3, 0, 2, 3, 4, 5, 6, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![10, -8, 5, 4, -13, 9, 2, 8])
def commands : List Command :=
  [(.commute, 24), (.braid, 25), (.commute, 27), (.commute, 28), (.commute, 29), (.commute, 30), (.braid, 31), (.braid, 33), (.commute, 35), (.braid, 36), (.commute, 38), (.commute, 39), (.commute, 40), (.cancel, 41), (.commute, 34), (.commute, 35), (.braid, 36), (.commute, 38), (.commute, 39), (.cancel, 40), (.commute, 32), (.commute, 33), (.commute, 34), (.commute, 35), (.braid, 36), (.commute, 38), (.cancel, 39), (.commute, 21), (.commute, 22), (.commute, 23), (.braid, 19), (.commute, 21)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk14R22
