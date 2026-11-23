import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block15 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk15R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 0, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 2, 3, 5, 4, 3, 5, 2, 6, 5, 4, 3, 1, 3, 2, 4, 3, 0, 2, 3, 4, 5, 6, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![10, -8, 5, 4, -13, 9, 2, 8])
def finish : State := ([4, 3, 2, 5, 0, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 2, 1, 3, 5, 4, 6, 5, 3, 1, 4, 3, 2, 3, 4, 1, 3, 0, 2, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![14, -7, 4, 4, -12, 7, 2, 6])
def commands : List Command :=
  [(.commute, 22), (.braid, 23), (.commute, 25), (.commute, 26), (.commute, 27), (.commute, 28), (.commute, 29), (.commute, 30), (.commute, 31), (.commute, 32), (.commute, 33), (.commute, 34), (.commute, 35), (.braid, 36), (.cancel, 38), (.cancel, 37), (.cancel, 36), (.cancel, 35), (.cancel, 34), (.braid, 26), (.commute, 28), (.commute, 29), (.commute, 22), (.commute, 23), (.commute, 24), (.commute, 25), (.braid, 26), (.commute, 24), (.commute, 21), (.commute, 22), (.commute, 16), (.commute, 3)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk15R22
