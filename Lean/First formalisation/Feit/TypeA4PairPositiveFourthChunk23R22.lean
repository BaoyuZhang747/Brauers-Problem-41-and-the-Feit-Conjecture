import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block23 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk23R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 5, 4, 3, 2, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 5, 6, 7, 3, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![8, -5, 4, 10, -13, 4, 5, 4])
def finish : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 5, 4, 7, 6, 5, 4, 3, 4, 2, 1, 3, 4, 5, 6, 7, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![7, -1, 4, 7, -11, 4, 4, 6])
def commands : List Command :=
  [(.cancel, 34), (.commute, 25), (.commute, 26), (.commute, 19), (.commute, 20), (.commute, 21), (.commute, 22), (.braid, 23), (.commute, 25), (.braid, 26), (.commute, 28), (.commute, 29), (.commute, 30), (.commute, 31), (.commute, 32), (.cancel, 33), (.commute, 28), (.commute, 29), (.commute, 30), (.commute, 31), (.cancel, 32), (.commute, 25), (.commute, 26), (.commute, 27), (.commute, 28), (.commute, 29), (.commute, 30), (.cancel, 31), (.commute, 18), (.commute, 19), (.commute, 20), (.braid, 21)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk23R22
