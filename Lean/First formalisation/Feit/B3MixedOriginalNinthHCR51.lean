import Feit.B3MixedOriginalNinthMatchedR51
import Feit.B3MixedOriginalHCUpperR51

/-! The original ninth branch constructs its own upper from the actual
Levi/parabolic K-module and same HC multiplicity-one constituent. The
root-pair/third-torus lower and natural full actor are retained by the
central-inflation consumer. No selected upper, lower extension, model
conclusion, or matched relation is a source assumption. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3MixedOriginalNinthHCR51
open E6OriginalBorelAmbientR44 E6LiteralNormalRestrictionR44
open CentralInflationGeometryR11 CentralInflationTransportR34

variable {G O N : Type} [Group G] [Finite G] [Group O] [Group N] [Finite N]

theorem original_ninth_from_HC (a : O →* MulAut G) [Finite (G ⋊[a] O)]
    (S T R : Subgroup G) [S.Normal] [(embedded a S).Normal]
    [IsMulCommutative T] [IsMulCommutative R]
    (hRS : R ≤ S) (hcover : S ⊔ T = ⊤) (hnoncomm : ¬ IsMulCommutative S)
    (hc : ∀ t : T, ∀ r : R, Commute (t : G) (r : G)) (hd : Disjoint T R)
    (hT : ∀ o t, t ∈ T → a o t ∈ T)
    (hR : ∀ o (r : R), a o (r : G) = r)
    (beta : R →* ℂˣ) (K : IntermediateField ℚ ℂ)
    (hbeta : characterField (fun r => (beta r : ℂ)) = K)
    (chi : Irr (embedded a S)) (hChiField : chi.field ≤ K)
    (Q : Subgroup (G ⋊[a] O)) (d : ℕ)
    (Xi : Representation K Q (Fin d → K)) (psiQ : OrdinaryIrreducibleCharacter Q)
    (hXi : (coordinateScalarExtension K.subtype Xi).character = psiQ.character)
    (hQcover : ∀ v : G ⋊[a] O, ∃ s : embedded a S, ∃ q : Q, v = (s : G ⋊[a] O) * q)
    (hinv : ∀ v : G ⋊[a] O, ∀ s : embedded a S, chi (conjugationAction (embedded a S) v s) = chi s)
    (hHC : characterInnerProduct (chi : embedded a S → ℂ)
      (inducedCharacterFunction (Q.subgroupOf (embedded a S))
        (fun c => psiQ.character ⟨((c : embedded a S) : G ⋊[a] O), c.property⟩)) = 1)
    (C : Subgroup (MulAut N)) (hC : ∀ n : N, MulAut.conj n ∈ C)
    (e : (G ⋊[a] O) ≃* C)
    (hS : (embedded a S).map e.toMonoidHom = innerSubgroup C hC)
    (project : N →* embedded a S)
    (hproject : ∀ n, e (project n : G ⋊[a] O) = innerMap C hC n)
    (chiN : OrdinaryIrreducibleCharacter N)
    (hinflate : ∀ n, chi (project n) = chiN.character n)
    (hA : BrauerRealisationInput (G ⋊[a] O)) (hCC : BrauerRealisationInput C)
    (hSub : ∀ H : Subgroup (G ⋊[a] O), BrauerRealisationInput H)
    (hCSub : ∀ H : Subgroup C, BrauerRealisationInput H) :
    ∃ P : CyclotomicMatchedPairRealization N chiN C,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  classical
  letI : Fintype (G ⋊[a] O) := Fintype.ofFinite _
  obtain ⟨X, hXfield⟩ := B3MixedOriginalHCUpperR51.exists_original_upper
    (embedded a S) Q K chi hChiField d Xi psiQ hXi hQcover hinv hHC
  exact B3MixedOriginalNinthMatchedR51.original_ninth_matched
    a S T R hRS hcover hnoncomm hc hd hT hR beta K hbeta chi X hXfield
    C hC e hS project hproject chiN hinflate hA hCC hSub hCSub

end Feit.B3MixedOriginalNinthHCR51
