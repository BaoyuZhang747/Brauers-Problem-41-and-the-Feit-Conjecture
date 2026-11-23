import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block25 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk25R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 5, 7, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![5, 2, 5, 5, -11, 5, 5, 4])
def finish : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 7, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 4, 7, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![4, 4, 5, 4, -10, 5, 4, 4])
def commands : List Command :=
  [(.commute, 14), (.commute, 15), (.commute, 16), (.commute, 17), (.braid, 18), (.commute, 20), (.commute, 21), (.braid, 22), (.commute, 24), (.commute, 25), (.commute, 26), (.cancel, 27), (.commute, 14), (.braid, 15), (.commute, 17), (.commute, 18), (.commute, 19), (.commute, 20), (.commute, 21), (.commute, 22), (.braid, 23), (.commute, 25), (.cancel, 26), (.commute, 13), (.commute, 14), (.braid, 15), (.commute, 17), (.commute, 18), (.commute, 19), (.commute, 20), (.braid, 21), (.commute, 23)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk25R22
