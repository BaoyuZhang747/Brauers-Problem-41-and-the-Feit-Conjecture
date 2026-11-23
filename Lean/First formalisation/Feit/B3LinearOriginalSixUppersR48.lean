import Feit.B3LinearOriginalUpperSourceR48
import Feit.B3LinearOriginalSixFamilyR48

/-! The SAME six original sign characters have actual upper extensions over
the prescribed fields Q,Q(sqrt(q)),Q. Each source record contains only the
literal K coinduction, HL/Murphy, normalizer and base-change dictionaries.
No upper character, trace equality or field-bound outcome is supplied.
The two hook characters' exact field lower bounds and the lower matched
construction remain separate, already available native consumers. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalSixUppersR48
open Representation B3LinearOriginalInducedResponseR48 B3LinearOriginalShapeSourceR48
open B3LinearOriginalUpperSourceR48 B3LinearOriginalSixFamilyR48 CyclicAutomorphismAmbient

def coefficientField (q : ℕ) (k : Fin 3) : IntermediateField ℚ ℂ :=
  if k=1 then IntermediateField.adjoin ℚ {((Real.sqrt (q : ℝ) : ℝ) : ℂ)} else ⊥

variable {G : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ)=(c : ℂ))

local instance originalSpaceAddCommGroup : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalSpaceModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))

variable (p : Fin 3 → IntertwiningMap (original B beta) (original B beta))
  (hp : ∀ k, IsIdempotentElem (p k))

local instance selectedAddCommGroup (k : Fin 3) : AddCommGroup ↥(p k).range.toSubmodule :=
  Submodule.addCommGroup (p k).range.toSubmodule
local instance selectedModule (k : Fin 3) : Module ℂ ↥(p k).range.toSubmodule :=
  Submodule.module (p k).range.toSubmodule

variable (A n Tab : Fin 3 → Type*) [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)]
  [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
  (q : ℕ) (S : ∀ k, RawShape (A:=A k) (n:=n k) (Tab:=Tab k)
    (p k).range.toRepresentation k ((q : ℝ) : ℂ))
  (phi : MulAut G)
  (AK nK TabK : Fin 3 × Bool → Type*)
  [∀ l, Ring (AK l)] [∀ l, Algebra (coefficientField q l.1) (AK l)]
  [∀ l, Fintype (nK l)] [∀ l, DecidableEq (nK l)]
  (U : ∀ l : Fin 3 × Bool, RawUpperSource (A:=AK l) (n:=nK l) (Tab:=TabK l)
    B beta hbeta (coefficientField q l.1) (p l.1) (hp l.1)
    (RawShape.localProjector (V := ↥(p l.1).range.toSubmodule) (rho := (p l.1).range.toRepresentation) (S l.1) l.2) phi)

include U in
theorem original_six_upper_extensions :
    ∃ X : Fin 3 × Bool → OrdinaryIrreducibleCharacter (Ambient phi),
      ∀ l, (X l).field ≤ coefficientField q l.1 ∧
        ∀ g : G, (X l).character (SemidirectProduct.inl g)=
          character (original B beta) p hp A n Tab (q : ℝ) S l g := by
  have hx (l : Fin 3 × Bool) := (U l).exists_upper (RawShape.local_idempotent (V := ↥(p l.1).range.toSubmodule) (rho := (p l.1).range.toRepresentation) (S l.1) l.2)
  choose X hfield htrace using hx
  refine ⟨X,fun l => ⟨hfield l,?_⟩⟩
  intro g
  exact htrace l g

end Feit.B3LinearOriginalSixUppersR48
