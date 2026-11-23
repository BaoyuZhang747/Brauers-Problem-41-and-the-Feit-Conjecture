import Feit.E6RationalBorelMatchedR44

/-! The rational linear B3 branch uses the literal rational Borel line beta,
with value one on the field actors. Only invariance of that original line
is needed; the Borel is not assumed pointwise fixed. The same upper ordinary
character and original automorphism ambient are retained, and the common
return is derived from their rational fields. The upper sign-range model
and its Jordan identification are separate native/source inputs. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3LinearOriginalRationalMatchedR48
open E6OriginalBorelAmbientR44 E6LiteralNormalRestrictionR44
open CentralInflationGeometryR11 CentralInflationTransportR34
universe u
variable {G O N : Type u} [Group G] [Group O] [Group N] [Finite N]
  (a : O →* MulAut G) (B : Subgroup G)
  (hB : ∀ o b, b ∈ B → a o b ∈ B)
  (beta : B →* ℂˣ)
  (hbeta : ∀ o (b : B), beta ⟨a o b, hB o b b.property⟩ = beta b)

def lowerLine : lower a B hB →* ℂˣ where
  toFun x := beta ⟨x.val.left, x.property⟩
  map_one' := beta.map_one
  map_mul' x y := by
    change beta ⟨x.val.left * a x.val.right y.val.left, _⟩ = _
    calc
      _ = beta ⟨x.val.left,x.property⟩ *
          beta ⟨a x.val.right y.val.left,hB _ _ y.property⟩ := beta.map_mul _ _
      _ = _ := congrArg (fun z => beta ⟨x.val.left,x.property⟩ * z)
        (hbeta x.val.right ⟨y.val.left,y.property⟩)

theorem lowerLine_base (b : B) :
    lowerLine a B hB beta hbeta ⟨SemidirectProduct.inl b.val,b.property⟩ = beta b := rfl

theorem lowerLine_actor (o : O) :
    lowerLine a B hB beta hbeta ⟨SemidirectProduct.inr o,B.one_mem⟩ = 1 := beta.map_one

variable (hrational : ∀ b : B, ∃ q : ℚ, (beta b : ℂ) = (q : ℂ))

include hrational in
theorem lowerLine_rational (x : lower a B hB) :
    (lowerLine a B hB beta hbeta x : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := by
  obtain ⟨q,hq⟩ := hrational ⟨x.val.left,x.property⟩
  change (beta ⟨x.val.left,x.property⟩ : ℂ) ∈ _
  rw [hq]
  exact IntermediateField.algebraMap_mem _ _

include hB hbeta hrational in
theorem original_rational_matched [Finite (G ⋊[a] O)]
    (S : Subgroup G) [(embedded a S).Normal]
    (hcover : ∀ g : G, ∃ s ∈ S, ∃ b ∈ B, s * b = g)
    (hproper : S ⊓ B < S)
    (X : Irr (G ⋊[a] O)) (rho : OrdinaryIrreducibleCharacter S)
    (hX : ∀ x : S, X (SemidirectProduct.inl (x : G)) = rho.character x)
    (hXfield : X.field ≤ ⊥)
    (C : Subgroup (MulAut N)) (hC : ∀ n : N, MulAut.conj n ∈ C)
    (e : (G ⋊[a] O) ≃* C)
    (hS : (embedded a S).map e.toMonoidHom = innerSubgroup C hC)
    (chi : OrdinaryIrreducibleCharacter N)
    (hchi : ∀ n, X (e.symm (innerMap C hC n)) = chi.character n)
    (hA : BrauerRealisationInput (G ⋊[a] O))
    (hCC : BrauerRealisationInput C)
    (hSub : ∀ U : Subgroup (G ⋊[a] O), BrauerRealisationInput U)
    (hCSub : ∀ U : Subgroup C, BrauerRealisationInput U) :
    ∃ P : CyclotomicMatchedPairRealization N chi C,
      P.pair.alpha.field = ⊥ ∧ P.pair.alpha.degree = 1 := by
  let H := lower a B hB
  let line := lowerLine a B hB beta hbeta
  let Y : Irr H := Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter line)
  have hYval (h : H) : Y h = (line h : ℂ) := by
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character line h
  let j : (embedded a S ⊓ H : Subgroup (G ⋊[a] O)) →* H :=
    Subgroup.inclusion inf_le_right
  have hYirr : Representation.IsIrreducible (Y.realization.representation.comp j) := by
    let R := OrdinaryIrreducibleCharacter.ofLinearCharacter (line.comp j)
    letI := R.irreducible
    apply MatchedTensorNormal.isIrreducible_of_character_eq R.representation
      (Y.realization.representation.comp j)
    funext x
    change R.character x = Y.realization.character (j x)
    rw [Irr.realization_character,hYval]
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character (line.comp j) x
  have hYfield : Y.field ≤ ⊥ := by
    apply characterField_le_iff.mpr
    intro x
    rw [hYval]
    exact lowerLine_rational a B hB beta hbeta hrational x
  have hLower : (originalLower (embedded a S) H Y hYirr).field = ⊥ := by
    change characterField (Y.realization.character ∘ j) = ⊥
    rw [Irr.realization_character]
    apply le_antisymm ?_ bot_le
    apply characterField_le_iff.mpr
    intro x
    change Y (j x) ∈ (⊥ : IntermediateField ℚ ℂ)
    rw [hYval]
    exact lowerLine_rational a B hB beta hbeta hrational (j x)
  exact E6KFixedOriginalInflationR38.exists_original_realization C hC e
    (embedded a S) H hS X Y (upper_restriction_irreducible a S X rho hX) hYirr
    ⊥ hXfield hYfield hLower (by simp [Y])
    hA (hSub H) hCC (hCSub (transportedLower C e H))
    (cover a S B hB hcover) (proper a S B hB hproper) chi hchi

end Feit.B3LinearOriginalRationalMatchedR48
