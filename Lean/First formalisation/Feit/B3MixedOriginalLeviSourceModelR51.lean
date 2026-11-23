import Feit.C2RegularUpperModelR40
import Feit.CoefficientNormalIntertwinersR2

/-! Produce the ACTUAL source module for the ninth mixed B3 HC argument.
The regular SO5-by-field K-model is selected by the retained Whittaker
multiplicity-one construction, then pulled back through the SAME surjective
GL1-trivial parabolic-by-field projection. Its scalar-extension trace and
literal original normal character are proved. No K-model is registered as
background and no value-field containment is converted into a model. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3MixedOriginalLeviSourceModelR51
open Representation ProjectiveMatrixDuality

theorem exists_original_levi_source_model
    {A0 Q : Type} [Group A0] [Fintype A0] [Group Q]
    (N0 H0 : Subgroup A0) [N0.Normal] (K : IntermediateField ℚ ℂ)
    (rho : Irr N0) (hfield : rho.field ≤ K) (Y : H0 →* ℂˣ)
    (hY : characterField (fun h => (Y h : ℂ)) ≤ K)
    (cover : ∀ a : A0, ∃ n : N0, ∃ h : H0, a = (n : A0) * (h : A0))
    (hinv : ∀ a : A0, ∀ n : N0, rho (conjugationAction N0 a n) = rho n)
    (hmult : characterInnerProduct (rho : N0 → ℂ)
      (inducedCharacterFunction (H0.subgroupOf N0)
        (fun c => (Y ⟨((c : N0) : A0), c.property⟩ : ℂ))) = 1)
    (projection : Q →* A0) (hprojection : Function.Surjective projection) :
    ∃ (d : ℕ) (Xi : Representation K Q (Fin d → K))
      (psiQ : OrdinaryIrreducibleCharacter Q),
      (coordinateScalarExtension K.subtype Xi).character = psiQ.character ∧
      ∀ q (hq : projection q ∈ N0), psiQ.character q = rho ⟨projection q,hq⟩ := by
  obtain ⟨d,T,_,hTC,hTnormal⟩ := C2RegularUpperModelR40.exists_upper_model
    N0 H0 K rho hfield Y hY cover hinv hmult
  let psiA : OrdinaryIrreducibleCharacter A0 :=
    OrdinaryIrreducibleCharacter.mk (G := A0) d
      (coordinateScalarExtension (K := K) (L := ℂ) (G := A0) (m := Fin d) K.subtype T) hTC
  refine ⟨d, T.comp projection, psiA.pullback projection hprojection, ?_, ?_⟩
  · rw [coordinateScalarExtension_domain_comp]
    rfl
  · intro q hq
    exact hTnormal ⟨projection q,hq⟩

end Feit.B3MixedOriginalLeviSourceModelR51
