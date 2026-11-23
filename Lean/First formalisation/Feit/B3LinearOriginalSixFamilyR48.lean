import Feit.B3LinearOriginalShapeSourceR48
import Feit.B3LinearOriginalSixDistinctR48
import Feit.B3LinearOriginalGlobalSignRangesR48

/-! Six actual irreducible characters from the three original selected
HL/Murphy blocks. The central corrected-square operator is on the WHOLE
induced representation; its literal restriction to each selected block is
identified with that block's corrected square. The scalar eigenvalues,
local and global irreducibilities, sign distinction and six count are all
derived. The whole-space centrality and operator restriction dictionary
remain explicit, separately checked original source bindings. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalSixFamilyR48
open Representation B3LinearOriginalProjectorR46 B3LinearCrossedOperatorsR46
open B3LinearOriginalShapeSourceR48 B3LinearOriginalGlobalSignRangesR48

variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (rho : Representation ℂ G V)
  (p : Fin 3 → IntertwiningMap rho rho) (hp : ∀ k, IsIdempotentElem (p k))
  (A n Tab : Fin 3 → Type*) [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)]
  [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
  (q : ℝ) (S : ∀ k, RawShape (A:=A k) (n:=n k) (Tab:=Tab k)
    (p k).range.toRepresentation k (q : ℂ))

def signedRange (l : Fin 3 × Bool) : IntertwiningMap rho rho :=
  globalProjector rho (p l.1) (hp l.1) ((S l.1).localProjector l.2)

theorem signedRange_idempotent (l : Fin 3 × Bool) :
    IsIdempotentElem (signedRange rho p hp A n Tab q S l) :=
  globalProjector_idempotent rho (p l.1) (hp l.1) _ ((S l.1).local_idempotent l.2)

theorem signedRange_irreducible (l : Fin 3 × Bool) :
    IsIrreducible (signedRange rho p hp A n Tab q S l).range.toRepresentation := by
  letI := (S l.1).local_irreducible l.2
  exact originalRange_irreducible rho (p l.1) (hp l.1) ((S l.1).localProjector l.2)

def character (l : Fin 3 × Bool) : Irr G :=
  ⟨(signedRange rho p hp A n Tab q S l).range.toRepresentation.character,
    ⟨OrdinaryIrreducibleCharacter.ofRepresentation _
      (signedRange_irreducible rho p hp A n Tab q S l),
      OrdinaryIrreducibleCharacter.ofRepresentation_character _
        (signedRange_irreducible rho p hp A n Tab q S l)⟩⟩

theorem character_value (l : Fin 3 × Bool) :
    (character rho p hp A n Tab q S l : G → ℂ)=
      (signedRange rho p hp A n Tab q S l).range.toRepresentation.character := rfl

theorem character_sign_distinct (k : Fin 3) :
    character rho p hp A n Tab q S (k,true) ≠ character rho p hp A n Tab q S (k,false) := by
  intro h
  apply (S k).local_characters_distinct
  calc
    _ = (signedRange rho p hp A n Tab q S (k,false)).range.toRepresentation.character :=
      originalRange_character rho (p k) (hp k) ((S k).localProjector false)
    _ = (signedRange rho p hp A n Tab q S (k,true)).range.toRepresentation.character :=
      congrArg (fun chi : Irr G => (chi : G → ℂ)) h.symm
    _ = _ := (originalRange_character rho (p k) (hp k) ((S k).localProjector true)).symm

variable (z : IntertwiningMap rho rho)
  (hz : ∀ x : IntertwiningMap rho rho, Commute z x)
  (hrestrict : ∀ k (x : ↥(p k).range.toSubmodule), z (x : V)=
    ((S k).alpha (((S k).correctedUnit : A k)^2) x : V))

include hrestrict in
theorem signedRange_value (l : Fin 3 × Bool) :
    z*signedRange rho p hp A n Tab q S l =
      ((q : ℂ)^residualExponent l.1) • signedRange rho p hp A n Tab q S l := by
  apply globalProjector_scalar rho (p l.1) (hp l.1) ((S l.1).localProjector l.2) z
  intro x
  rw [hrestrict]
  have hlocal : (S l.1).alpha (((S l.1).correctedUnit : A l.1)^2)=
      ((q : ℂ)^residualExponent l.1) • (1 : IntertwiningMap
        (p l.1).range.toRepresentation (p l.1).range.toRepresentation) := by
    rw [(S l.1).corrected_square,map_smul,map_one]
  rw [hlocal]
  rfl

include hz hrestrict in
theorem original_six_characters_distinct (hq : 1 < q) :
    Function.Injective (character rho p hp A n Tab q S) :=
  B3LinearOriginalSixDistinctR48.original_six_injective rho
    (signedRange rho p hp A n Tab q S) (signedRange_idempotent rho p hp A n Tab q S)
    z hz q hq (signedRange_value rho p hp A n Tab q S z hrestrict)
    (signedRange_irreducible rho p hp A n Tab q S) (character rho p hp A n Tab q S)
    (character_value rho p hp A n Tab q S) (character_sign_distinct rho p hp A n Tab q S)

include hz hrestrict in
theorem original_six_character_count (hq : 1 < q) :
    Nat.card (Set.range (character rho p hp A n Tab q S))=6 := by
  rw [Nat.card_range_of_injective
    (original_six_characters_distinct rho p hp A n Tab q S z hz hrestrict hq)]
  simp

end Feit.B3LinearOriginalSixFamilyR48
