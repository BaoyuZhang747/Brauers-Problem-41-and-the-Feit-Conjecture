import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block11 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk11R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 1, 3, 4, 5, 6, 2, 3, 2, 1, 4, 3, 5, 4, 0, 2, 3, 1, 4, 3, 5, 4, 6, 5, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![6, -7, 4, 4, -9, 2, 5, 12])
def finish : State := ([4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 0, 3, 1, 2, 3, 4, 5, 6, 3, 2, 4, 3, 1, 3, 4, 2, 3, 5, 2, 4, 0, 2, 3, 1, 4, 3, 5, 4, 6, 5, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![6, -7, 4, 4, -9, 2, 5, 12])
def commands : List Command :=
  [(.commute, 31), (.commute, 32), (.commute, 22), (.braid, 23), (.commute, 25), (.commute, 26), (.commute, 27), (.commute, 28), (.braid, 29), (.commute, 22), (.commute, 23), (.braid, 24), (.commute, 26), (.commute, 27), (.commute, 21), (.braid, 22), (.commute, 24), (.commute, 25), (.commute, 20), (.commute, 16), (.commute, 17), (.braid, 18), (.braid, 20), (.commute, 22), (.commute, 23), (.commute, 24), (.braid, 25), (.braid, 27), (.commute, 29), (.braid, 30), (.braid, 32), (.commute, 34)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk11R22
