import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block24 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk24R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 5, 4, 7, 6, 5, 4, 3, 4, 2, 1, 3, 4, 5, 6, 7, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![7, -1, 4, 7, -11, 4, 4, 6])
def finish : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 5, 7, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![5, 2, 5, 5, -11, 5, 5, 4])
def commands : List Command :=
  [(.commute, 23), (.commute, 24), (.braid, 25), (.commute, 27), (.commute, 28), (.commute, 29), (.cancel, 30), (.commute, 23), (.commute, 15), (.commute, 16), (.commute, 17), (.commute, 18), (.commute, 19), (.commute, 20), (.braid, 21), (.braid, 23), (.commute, 25), (.commute, 26), (.commute, 27), (.commute, 28), (.cancel, 29), (.commute, 16), (.commute, 17), (.braid, 18), (.commute, 20), (.commute, 21), (.commute, 22), (.commute, 23), (.braid, 24), (.commute, 26), (.commute, 27), (.cancel, 28)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk24R22
