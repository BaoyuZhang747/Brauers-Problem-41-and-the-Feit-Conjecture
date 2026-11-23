import Feit.B3MixedOriginalHCFieldModelR51
import Feit.CyclicExtensionCharacters

/-! Turn the SAME actual HC K-model into the original ordinary upper extension.
Its field containment follows from the trace of matrices over K. This removes
an arbitrary upper-character/field premise from the ninth mixed B3 caller;
the original Levi/GG input and full actor binding remain separate. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace Feit.B3MixedOriginalHCUpperR51
open Representation

theorem exists_original_upper {A : Type} [Group A] [Fintype A]
    (N H : Subgroup A) [N.Normal] (K : IntermediateField ℚ ℂ)
    (chi : Irr N) (hfield : chi.field ≤ K) (d : ℕ)
    (Xi : Representation K H (Fin d → K))
    (Y : OrdinaryIrreducibleCharacter H)
    (hXi : (coordinateScalarExtension K.subtype Xi).character = Y.character)
    (cover : ∀ a : A, ∃ n : N, ∃ h : H, a = (n : A) * (h : A))
    (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (hmult : characterInnerProduct (chi : N → ℂ)
      (inducedCharacterFunction (H.subgroupOf N)
        (fun c => Y.character ⟨((c : N) : A), c.property⟩)) = 1) :
    ∃ X : CharacterExtensions N chi, X.val.field ≤ K := by
  trace "HCUPPER stage 1: before model extraction"
  obtain ⟨n, T, _, hTC, hTnormal⟩ :=
    B3MixedOriginalHCFieldModelR51.exists_original_upper_model
      N H K chi hfield d Xi Y hXi cover hinv hmult
  trace "HCUPPER stage 2: after model extraction"
  let X : OrdinaryIrreducibleCharacter A :=
    OrdinaryIrreducibleCharacter.mk (G := A) n
      (coordinateScalarExtension (K := K) (L := ℂ) (G := A) (m := Fin n) K.subtype T) hTC
  trace "HCUPPER stage 3: ordinary model selected"
  have hX : (Irr.ofOrdinary X : A → ℂ) =
      (coordinateScalarExtension K.subtype T).character :=
    rfl
  trace "HCUPPER stage 4: explicit trace identity"
  have hrestrict : ∀ x : N, Irr.ofOrdinary X (x : A) = chi x := by
    intro x
    rw [show Irr.ofOrdinary X (x : A) =
      (coordinateScalarExtension K.subtype T).character (x : A) from congrFun hX (x : A)]
    exact hTnormal x
  trace "HCUPPER stage 5: restriction proved"
  refine ⟨⟨Irr.ofOrdinary X, hrestrict⟩, ?_⟩
  apply characterField_le_iff.mpr
  intro a
  rw [show Irr.ofOrdinary X a =
    (coordinateScalarExtension K.subtype T).character a from congrFun hX a]
  rw [coordinateScalarExtension_character]
  trace "HCUPPER stage 6: final K-value membership"
  exact (T.character a).property

set_option pp.maxSteps 20000 in
#check exists_original_upper
end Feit.B3MixedOriginalHCUpperR51
