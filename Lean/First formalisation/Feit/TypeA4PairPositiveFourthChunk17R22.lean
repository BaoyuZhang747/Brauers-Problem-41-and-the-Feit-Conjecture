import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block17 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk17R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 2, 1, 3, 5, 4, 6, 5, 3, 1, 4, 2, 3, 1, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![15, -8, 5, 5, -10, 3, 3, 3])
def finish : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 5, 6, 4, 5, 3, 2, 4, 3, 1, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 3, 1, 2, 3, 0, 2, 1, 0, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![17, -8, 4, 4, -7, 2, 2, 2])
def commands : List Command :=
  [(.commute, 23), (.commute, 24), (.braid, 25), (.cancel, 27), (.commute, 21), (.commute, 19), (.commute, 17), (.commute, 18), (.braid, 19), (.braid, 21), (.commute, 23), (.commute, 24), (.commute, 25), (.cancel, 26), (.commute, 22), (.commute, 20), (.commute, 15), (.commute, 16), (.commute, 17), (.commute, 18), (.commute, 19), (.braid, 20), (.braid, 22), (.commute, 24), (.cancel, 25), (.commute, 53), (.commute, 54), (.commute, 52), (.braid, 50), (.braid, 52), (.braid, 54), (.commute, 56)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk17R22
