import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block18 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk18R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 5, 6, 4, 5, 3, 2, 4, 3, 1, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 3, 1, 2, 3, 0, 2, 1, 0, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![17, -8, 4, 4, -7, 2, 2, 2])
def finish : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 5, 6, 4, 5, 3, 2, 4, 3, 1, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 6, 2, 5, 4, 7, 6, 5, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![15, -8, 6, 4, -10, 4, 5, 4])
def commands : List Command :=
  [(.commute, 57), (.commute, 58), (.cancel, 59), (.cancel, 58), (.commute, 55), (.commute, 53), (.commute, 51), (.commute, 52), (.braid, 53), (.braid, 55), (.cancel, 57), (.commute, 52), (.commute, 53), (.braid, 50), (.commute, 52), (.braid, 53), (.commute, 55), (.cancel, 56), (.cancel, 55), (.commute, 52), (.commute, 53), (.cancel, 54), (.cancel, 53), (.cancel, 52), (.cancel, 51), (.cancel, 50), (.cancel, 49), (.commute, 45), (.commute, 46), (.commute, 47), (.cancel, 48), (.commute, 41)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk18R22
