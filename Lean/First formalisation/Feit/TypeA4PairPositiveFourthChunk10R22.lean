import Feit.TypeA4PairTorusWordReductionR22

/-! Independent block10 of the original280-letter certificate.
Only list/Cartan/integer checking; actual soundness is the shared parent.
WORK, not yet compiled. -/
namespace Feit.TypeA4PairPositiveFourthChunk10R22
open TypeA4PairTorusWordReductionR22

def start : State := ([4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 1, 3, 4, 5, 6, 2, 3, 1, 4, 3, 5, 4, 0, 2, 3, 1, 4, 3, 2, 5, 4, 3, 6, 5, 4, 3, 2, 0, 1, 3, 1, 2, 3, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![4, -8, 1, 1, -1, 2, 2, 15])
def finish : State := ([4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 1, 3, 4, 5, 6, 2, 3, 2, 1, 4, 3, 5, 4, 0, 2, 3, 1, 4, 3, 5, 4, 6, 5, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4, 1, 3, 2, 0, 1, 3, 2, 1, 3, 1, 0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 7, 6, 5, 4], ![6, -7, 4, 4, -9, 2, 5, 12])
def commands : List Command :=
  [(.braid, 53), (.braid, 55), (.cancel, 57), (.commute, 52), (.commute, 53), (.braid, 50), (.commute, 52), (.braid, 53), (.commute, 55), (.cancel, 56), (.cancel, 55), (.commute, 52), (.commute, 53), (.cancel, 54), (.cancel, 53), (.cancel, 52), (.cancel, 51), (.cancel, 50), (.cancel, 49), (.commute, 46), (.commute, 47), (.cancel, 48), (.commute, 43), (.commute, 44), (.commute, 45), (.commute, 46), (.cancel, 47), (.commute, 24), (.braid, 25), (.commute, 27), (.commute, 28), (.braid, 29)]

theorem checked : run commands start = some finish := by decide +kernel

end Feit.TypeA4PairPositiveFourthChunk10R22
