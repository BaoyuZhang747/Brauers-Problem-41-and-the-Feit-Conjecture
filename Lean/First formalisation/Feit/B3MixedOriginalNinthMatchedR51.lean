import Feit.B3MixedOriginalNinthLowerR51
import Feit.B3MixedOriginalLowerDataR51
import Feit.E6KFixedOriginalInflationR38
import Feit.CharacterFieldMultiplicityR12

/-! Match the SAME ninth K-upper with its actual root-pair/third-torus lower.
The original spinor supplement yields the ambient cover; commutativity and
the nonabelian spinor kernel yield properness. Central inflation preserves
the original Spin character and natural automorphism group. The upper is an
intermediate native HC output, never an established-background assumption. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3MixedOriginalNinthMatchedR51
open E6OriginalBorelAmbientR44 E6LiteralNormalRestrictionR44
open CentralInflationGeometryR11 CentralInflationTransportR34

variable {G O N : Type} [Group G] [Finite G] [Group O] [Group N] [Finite N]

theorem original_ninth_matched (a : O →* MulAut G) [Finite (G ⋊[a] O)]
    (S T R : Subgroup G) [S.Normal] [(embedded a S).Normal]
    [IsMulCommutative T] [IsMulCommutative R]
    (hRS : R ≤ S) (hcover : S ⊔ T = ⊤) (hnoncomm : ¬ IsMulCommutative S)
    (hc : ∀ t : T, ∀ r : R, Commute (t : G) (r : G)) (hd : Disjoint T R)
    (hT : ∀ o t, t ∈ T → a o t ∈ T)
    (hR : ∀ o (r : R), a o (r : G) = r)
    (beta : R →* ℂˣ) (K : IntermediateField ℚ ℂ)
    (hbeta : characterField (fun r => (beta r : ℂ)) = K)
    (chi : Irr (embedded a S)) (X : CharacterExtensions (embedded a S) chi)
    (hXfield : X.val.field ≤ K)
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
  let U := T ⊔ R
  let ep := FixedCoverCarrierLineR36.productEquiv T R hc hd
  letI : IsMulCommutative U := ⟨⟨fun x y => by
    apply ep.symm.injective
    rw [map_mul, map_mul]
    exact Prod.ext (mul_comm' _ _) (mul_comm' _ _)⟩⟩
  letI : IsMulCommutative (S ⊓ U : Subgroup G) := ⟨⟨fun x y => by
    apply Subtype.ext
    exact congrArg (fun u : U => (u : G))
      (mul_comm' (⟨x.val, x.property.2⟩ : U) ⟨y.val, y.property.2⟩)⟩⟩
  have hproper : S ⊓ U < S :=
    B3MixedOriginalLowerDataR51.inside_proper (S ⊓ U) S inf_le_left hnoncomm
  have hfactor : ∀ g : G, ∃ s ∈ S, ∃ u ∈ U, s * u = g := by
    intro g
    have hg : g ∈ S ⊔ T := by rw [hcover]; exact Subgroup.mem_top _
    obtain ⟨s, hs, t, ht, he⟩ := Subgroup.mem_sup_of_normal_left.mp hg
    exact ⟨s, hs, t, (show T ≤ U from le_sup_left) ht, he⟩
  obtain ⟨hU, Yline, hYfield, hYnormalField⟩ :=
    B3MixedOriginalNinthLowerR51.original_ninth_lower a S T R hRS hc hd hT hR beta
  let H := lower a U hU
  let Y : Irr H := Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter Yline)
  have hYval (h : H) : Y h = (Yline h : ℂ) :=
    OrdinaryIrreducibleCharacter.ofLinearCharacter_character Yline h
  let j : (embedded a S ⊓ H : Subgroup (G ⋊[a] O)) →* H := Subgroup.inclusion inf_le_right
  have hYirr : Representation.IsIrreducible (Y.realization.representation.comp j) := by
    let W := OrdinaryIrreducibleCharacter.ofLinearCharacter (Yline.comp j)
    letI := W.irreducible
    apply MatchedTensorNormal.isIrreducible_of_character_eq W.representation
      (Y.realization.representation.comp j)
    funext x
    change W.character x = Y.realization.character (j x)
    rw [Irr.realization_character, hYval]
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character (Yline.comp j) x
  have hYbound : Y.field ≤ K := by
    change characterField (Y : H → ℂ) ≤ K
    have he : (Y : H → ℂ) = fun h => (Yline h : ℂ) := funext hYval
    rw [he, hYfield, hbeta]
  have hLower : (originalLower (embedded a S) H Y hYirr).field = K := by
    change characterField (Y.realization.character ∘ j) = K
    rw [Irr.realization_character]
    have he : (Y : H → ℂ) ∘ j = fun m => (Yline (Subgroup.inclusion inf_le_right m) : ℂ) :=
      funext (fun m => hYval (j m))
    rw [he, hYnormalField, hbeta]
  have hXirr : Representation.IsIrreducible
      (X.val.realization.representation.comp (embedded a S).subtype) := by
    letI : Fintype (embedded a S) := Fintype.ofFinite _
    apply CharacterFieldMultiplicityR12.irreducible_of_irr_character chi
    funext x
    change X.val.realization.character (x : G ⋊[a] O) = chi x
    rw [Irr.realization_character]
    exact X.property x
  have horiginal : ∀ n, X.val (e.symm (innerMap C hC n)) = chiN.character n := by
    intro n
    rw [← hproject, e.symm_apply_apply]
    exact (X.property (project n)).trans (hinflate n)
  exact E6KFixedOriginalInflationR38.exists_original_realization C hC e
    (embedded a S) H hS X.val Y hXirr hYirr K hXfield hYbound hLower
    (by simp [Y]) hA (hSub H) hCC (hCSub (transportedLower C e H))
    (cover a S U hU hfactor) (proper a S U hU hproper) chiN horiginal

end Feit.B3MixedOriginalNinthMatchedR51
