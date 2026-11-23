import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block16 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk16R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 5, 0, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 2, 1, 3, 5, 4, 6, 5, 3, 1, 4, 3, 2, 3, 4, 1, 3, 0, 2, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![14, -7, 4, 4, -12, 7, 2, 6])
def finish : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 2, 1, 3, 5, 4, 6, 5, 3, 1, 4, 2, 3, 1, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![15, -8, 5, 5, -10, 3, 3, 3])
def commands : List Command :=
  [(.commute, 4), (.commute, 5), (.commute, 6), (.commute, 7), (.commute, 8), (.commute, 9), (.commute, 10), (.braid, 11), (.commute, 13), (.braid, 14), (.braid, 16), (.commute, 18), (.commute, 19), (.commute, 20), (.commute, 21), (.braid, 22), (.braid, 24), (.commute, 26), (.braid, 27), (.braid, 29), (.commute, 31), (.commute, 32), (.cancel, 33), (.cancel, 32), (.cancel, 31), (.cancel, 30), (.braid, 25), (.commute, 27), (.commute, 28), (.cancel, 29), (.commute, 27), (.cancel, 28)]

theorem checked : run commands start = some finish := by decide

end Feit.TypeA4PairPositiveFourthChunk16R22
