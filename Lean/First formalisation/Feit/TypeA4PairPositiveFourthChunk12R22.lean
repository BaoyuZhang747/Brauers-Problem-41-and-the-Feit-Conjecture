import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block12 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk12R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 0, 3, 1, 2, 3, 4, 5, 6, 3, 2, 4, 3, 1, 3, 4, 2, 3, 5, 2, 4, 0, 2, 3, 1, 4, 3, 5, 4, 6, 5, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![6, -7, 4, 4, -9, 2, 5, 12])
def finish : State := ([4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 6, 5, 4, 3, 2, 0, 3, 1, 2, 3, 6, 4, 5, 6, 3, 2, 4, 3, 1, 3, 2, 4, 5, 3, 4, 0, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![9, -6, 4, 4, -12, 6, 3, 10])
def commands : List Command :=
  [(.commute, 35), (.braid, 36), (.commute, 38), (.commute, 39), (.commute, 40), (.commute, 41), (.commute, 42), (.commute, 43), (.commute, 44), (.commute, 45), (.cancel, 46), (.cancel, 45), (.commute, 43), (.cancel, 44), (.commute, 41), (.commute, 42), (.cancel, 43), (.commute, 39), (.commute, 40), (.commute, 41), (.cancel, 42), (.commute, 33), (.commute, 31), (.braid, 11), (.commute, 13), (.commute, 14), (.commute, 15), (.commute, 16), (.commute, 17), (.commute, 18), (.commute, 19), (.commute, 20)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk12R22
