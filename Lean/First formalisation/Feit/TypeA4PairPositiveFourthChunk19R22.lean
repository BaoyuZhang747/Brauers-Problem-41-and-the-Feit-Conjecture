import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block19 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk19R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 5, 6, 4, 5, 3, 2, 4, 3, 1, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 6, 2, 5, 4, 7, 6, 5, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![15, -8, 6, 4, -10, 4, 5, 4])
def finish : State := ([4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 4, 3, 1, 5, 6, 4, 5, 3, 2, 4, 3, 7, 6, 5, 4, 3, 1, 2, 3, 0, 2, 4, 3, 1, 5, 4, 6, 3, 5, 7, 6, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![13, -8, 6, 6, -11, 4, 5, 4])
def commands : List Command :=
  [(.commute, 42), (.commute, 43), (.commute, 44), (.commute, 45), (.commute, 46), (.cancel, 47), (.commute, 32), (.commute, 24), (.commute, 25), (.commute, 26), (.commute, 27), (.braid, 28), (.braid, 30), (.braid, 32), (.commute, 34), (.commute, 35), (.commute, 36), (.commute, 37), (.commute, 38), (.commute, 39), (.commute, 40), (.commute, 41), (.commute, 42), (.commute, 43), (.commute, 44), (.commute, 45), (.cancel, 46), (.cancel, 45), (.commute, 42), (.commute, 43), (.cancel, 44), (.commute, 39)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk19R22
