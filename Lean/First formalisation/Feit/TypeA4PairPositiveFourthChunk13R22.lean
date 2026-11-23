import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block13 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk13R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 6, 5, 4, 3, 2, 0, 3, 1, 2, 3, 6, 4, 5, 6, 3, 2, 4, 3, 1, 3, 2, 4, 5, 3, 4, 0, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![9, -6, 4, 4, -12, 6, 3, 10])
def finish : State := ([4, 3, 2, 0, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 2, 3, 4, 5, 6, 4, 3, 4, 2, 5, 4, 3, 1, 3, 2, 4, 5, 3, 4, 0, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![9, -6, 4, 4, -12, 6, 3, 10])
def commands : List Command :=
  [(.commute, 21), (.braid, 22), (.commute, 24), (.commute, 25), (.commute, 10), (.braid, 11), (.commute, 13), (.commute, 14), (.commute, 15), (.commute, 16), (.commute, 17), (.commute, 18), (.commute, 19), (.braid, 20), (.commute, 22), (.commute, 9), (.commute, 10), (.braid, 11), (.commute, 13), (.commute, 14), (.commute, 8), (.commute, 9), (.commute, 10), (.braid, 11), (.commute, 13), (.braid, 14), (.commute, 16), (.commute, 17), (.braid, 18), (.commute, 20), (.commute, 21), (.braid, 22)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk13R22
