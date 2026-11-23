import Feit.EvenDOuterTrialityRootCertificateR44

/-! The exact remaining pinned A1 step of manuscript ED4-O15. The roots
fixed by pinned triality form A2. Six explicit words in its two root
reflections move each fixed root to alpha2 while commuting with triality.
Transporting the already checked (2,1,1,0) vector back gives a fixed integral
cocharacter whose zero roots are precisely the original chosen ±delta.
This reuses the existing D4 root numbering and does not repeat the large
outer-coset enumeration or reconstruct general Weyl group theory.

The current original action must first be conjugated to pinned triality
(or its inverse) using the retained regular chamber and standard Weyl
chamber conjugacy. Interpreting these actual reflection words/cocharacters
in the same adjoint group and selected Levi remains the precise root-model
source binding; no arbitrary desired stable parabolic is assumed. -/

set_option Elab.async false
set_option maxRecDepth 16384
namespace Feit.EvenDTrialityA1PinnedTransportR45
open EvenDOuterTrialityRootCertificateR44
open EvenDTrialityA2CocharactersR43 (root pairing)
open scoped Matrix

/-- Reflection in b=e1+e2, one root of the fixed A2 subsystem. -/
def reflectionB : Mat := !![0,-1,0,0; -1,0,0,0; 0,0,1,0; 0,0,0,1]
/-- Reflection in alpha2=e2-e3, a second fixed A2 root. -/
def reflectionAlpha2 : Mat := !![1,0,0,0; 0,0,1,0; 0,1,0,0; 0,0,0,1]
def alpha2 : Vec := ![0,1,-1,0]

/-- Literal A2 reflection words, with no externally evaluated data. -/
def word : Fin 6 → Mat :=
  ![1, reflectionB, reflectionAlpha2, reflectionB*reflectionAlpha2,
    reflectionAlpha2*reflectionB, reflectionB*reflectionAlpha2*reflectionB]

def selectedParabolic (j : Fin 6) : Vec := (word j).transpose.mulVec a1Parabolic

theorem words_orthogonal (j : Fin 6) :
    word j * (word j).transpose=1 := by
  revert j
  decide

theorem words_commute_triality (j : Fin 6) :
    word j * gammaNumerator=gammaNumerator * word j := by
  revert j
  decide

/-- The literal word selected for each of the six fixed roots. Its
correctness is checked below on the full finite root domain. -/
def chosenWord (i j : Fin 4) (u : Bool) : Fin 6 :=
  if i=0 then
    if j=1 then (if u then 5 else 3) else (if u then 4 else 1)
  else if u then 0 else 2

/-- On each actual pinned fixed root, one of the six literal words gives
exactly the original A1 Levi root pair, with the same invariant cocharacter.
The inverse triality orientation has the same fixed vectors. -/
theorem original_fixed_root_parabolic :
    ∀ i j : Fin 4, i<j → ∀ u v : Bool,
      gammaNumerator.mulVec (root i j u v)=2 • root i j u v →
      ∃ k : Fin 6,
        (word k).mulVec (root i j u v)=alpha2 ∧
        gammaNumerator.mulVec (selectedParabolic k)=2 • selectedParabolic k ∧
        gammaNumerator.transpose.mulVec (selectedParabolic k)=2 • selectedParabolic k ∧
        ∀ a b : Fin 4, a<b → ∀ c d : Bool,
          pairing (root a b c d) (selectedParabolic k)=0 ↔
            root a b c d=root i j u v ∨ root a b c d= -root i j u v := by
  have certificate : ∀ i j : Fin 4, i<j → ∀ u v : Bool,
      gammaNumerator.mulVec (root i j u v)=2 • root i j u v →
      (word (chosenWord i j u)).mulVec (root i j u v)=alpha2 ∧
      gammaNumerator.mulVec (selectedParabolic (chosenWord i j u))=
        2 • selectedParabolic (chosenWord i j u) ∧
      gammaNumerator.transpose.mulVec (selectedParabolic (chosenWord i j u))=
        2 • selectedParabolic (chosenWord i j u) ∧
      ∀ a b : Fin 4, a<b → ∀ c d : Bool,
        pairing (root a b c d) (selectedParabolic (chosenWord i j u))=0 ↔
          root a b c d=root i j u v ∨ root a b c d= -root i j u v := by
    decide
  intro i j hij u v hfix
  exact ⟨chosenWord i j u,certificate i j hij u v hfix⟩

end Feit.EvenDTrialityA1PinnedTransportR45
