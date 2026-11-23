import Feit.TwiceOddCoverSelectionR2
import Feit.TwiceOddLowerInvarianceR2
import Feit.TwiceOddCoverActionR2
import Feit.RationalOddRestrictionMatchedPairR2
import Feit.MatchedRealizationOriginalCoordinatesR2

/-! The literal twice-odd-degree source proposition. The finite operator
cover, scalar and Sylow geometry, actual restriction, rational invariant
degree-two constituent, permutation virtual character and identity duality
are constructed before invoking the checked odd-duality theorem.

The core states each Brauer realization on its actual constructed finite
group. The ordinary-character wrapper uses the general published finite-group
Brauer realization theorem, together with the published degree-divides-order
theorem. No selected character, cover, action, virtual character, multiplicity
parity, or matched-pair conclusion is an input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceTwiceOddDegreeR2
open TwiceOddOperatorCoverR2 TwiceOddSylowCoverR2 TwiceOddNormalCharacterR2
open TwiceOddCoverSelectionR2 TwiceOddLowerCharacterR2

section Core
variable {T V : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t) (hfaithful : Function.Injective R)
  (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))
  (hdegree : TwiceOddRestrictionDegreesR2.OrdinaryDegreeDividesOrderInput)
  (hBrauer : BrauerRealisationInput (normalSylow χ R hχ hfaithful B))
  (hrational : χ.field = ⊥) (hZ : Nat.card (Subgroup.center T) = 2)
  (s : ℕ) (hd : Module.finrank ℂ V = 2 * s) (hs : Odd s)

def selectedLower : Irr
    (N χ R hχ hfaithful B ⊓ lower χ R hχ hfaithful B : Subgroup (E χ R hχ hfaithful B)) :=
  lowerCharacter χ R hχ hfaithful B hZ s hd hs
    (selected χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs)

theorem selectedLower_degree :
    (selectedLower χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs).degree = 2 := by
  rw [selectedLower, lowerCharacter_degree, selected_degree]

theorem selectedLower_field :
    (selectedLower χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs).field = ⊥ := by
  rw [selectedLower, lowerCharacter_field, selected_field]

theorem selectedLower_invariant
    (h : lower χ R hχ hfaithful B)
    (x : (N χ R hχ hfaithful B ⊓ lower χ R hχ hfaithful B : Subgroup (E χ R hχ hfaithful B))) :
    selectedLower χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs
      (CoprimeMultiplicitySourceGeometryR2.intersectionAction
        (N χ R hχ hfaithful B) (lower χ R hχ hfaithful B) h x) =
      selectedLower χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs x :=
  TwiceOddLowerInvarianceR2.lowerCharacter_invariant χ R hχ hfaithful B hZ s hd hs
    (sourceSelectionStable χ R hχ hfaithful B) _
    (selected_invariant χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs) h x

theorem selectedLower_odd_multiplicity :
    Odd (RestrictionSelectedRationalR2.multiplicity
      (N χ R hχ hfaithful B) (lower χ R hχ hfaithful B)
      (normalCharacter χ R hχ hfaithful B)
      (selectedLower χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs)) := by
  rw [selectedLower, lowerCharacter_multiplicity]
  exact selected_odd_multiplicity χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs

variable
  (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T))
  (hBtwo : IsPGroup 2 B)


variable
  (hA : BrauerRealisationInput (SourceOddDualitySystemsR2.UpperCover (N χ R hχ hfaithful B) (lower χ R hχ hfaithful B) (normalCharacter χ R hχ hfaithful B) (selectedLower χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs) (normal_sup_lower χ R hχ hfaithful B hB hBtwo) (normalCharacter_invariant χ R hχ hfaithful B) (selectedLower_invariant χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs)))
  (hL : BrauerRealisationInput (SourceOddDualitySystemsR2.LowerCover (N χ R hχ hfaithful B) (lower χ R hχ hfaithful B) (normalCharacter χ R hχ hfaithful B) (selectedLower χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs) (normal_sup_lower χ R hχ hfaithful B hB hBtwo) (normalCharacter_invariant χ R hχ hfaithful B) (selectedLower_invariant χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs)))
  (hG : BrauerRealisationInput (CentralCocycleExtension.Extension
    (OddDualityFiberGeometryR2.normal (N χ R hχ hfaithful B) (lower χ R hχ hfaithful B))
    (SourceOddDualitySystemsR2.tensorFactor (N χ R hχ hfaithful B) (lower χ R hχ hfaithful B) (normalCharacter χ R hχ hfaithful B) (selectedLower χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs) (normal_sup_lower χ R hχ hfaithful B hB hBtwo) (normalCharacter_invariant χ R hχ hfaithful B) (selectedLower_invariant χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs))))
  (hQ : BrauerRealisationInput (CentralCocycleExtension.Extension
    (OddDualityFiberGeometryR2.normal (N χ R hχ hfaithful B) (lower χ R hχ hfaithful B))
    (SourceOddDualitySystemsR2.tensorFactor (N χ R hχ hfaithful B) (lower χ R hχ hfaithful B) (normalCharacter χ R hχ hfaithful B) (selectedLower χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs) (normal_sup_lower χ R hχ hfaithful B hB hBtwo) (normalCharacter_invariant χ R hχ hfaithful B) (selectedLower_invariant χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs)) ⧸
      CentralCocycleExtension.normal (OddDualityFiberGeometryR2.normal (N χ R hχ hfaithful B) (lower χ R hχ hfaithful B))
        (SourceOddDualitySystemsR2.tensorFactor (N χ R hχ hfaithful B) (lower χ R hχ hfaithful B) (normalCharacter χ R hχ hfaithful B) (selectedLower χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs) (normal_sup_lower χ R hχ hfaithful B hB hBtwo) (normalCharacter_invariant χ R hχ hfaithful B) (selectedLower_invariant χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs))))

include hA hL hG hQ in
/-- Specific-cover form, with the actual selected constituent fixed before
the four indicated published realization inputs. -/
theorem exists_matched_pair :
    ∃ P : CyclotomicMatchedPairRealization T χ.realization (B.comap (outerAutomorphismMap T)),
      P.pair.alpha.field = ⊥ ∧ P.pair.alpha.degree = 2 := by
  have hχNrat : (normalCharacter χ R hχ hfaithful B).field = ⊥ := by rw [normalCharacter_field, hrational]
  have hβrat := selectedLower_field χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs
  have hβdegree := selectedLower_degree χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs
  obtain ⟨P, f, _, hf⟩ := RationalOddRestrictionMatchedPairR2.exists_matched_pair
    (N χ R hχ hfaithful B) (lower χ R hχ hfaithful B) (normalCharacter χ R hχ hfaithful B) (selectedLower χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs) (normal_sup_lower χ R hχ hfaithful B hB hBtwo) (normalCharacter_invariant χ R hχ hfaithful B) (selectedLower_invariant χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs) hχNrat hβrat
    (centralizer_le_lower χ R hχ hfaithful B)
    (intersection_proper χ R hχ hfaithful B hZ s hd hs)
    (selectedLower_odd_multiplicity χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs)
    hA hL hG hQ
  have htrace (n : (N χ R hχ hfaithful B)) : (normalCharacter χ R hχ hfaithful B).realization.character n =
      χ.realization.character ((normalEquiv χ R hχ hfaithful B).symm n) := by
    rw [Irr.realization_character, normalCharacter_apply, Irr.realization_character]
  let P' := P.originalCoordinates (normalEquiv χ R hχ hfaithful B).symm χ.realization
    (B.comap (outerAutomorphismMap T)) htrace
    (TwiceOddCoverActionR2.conjugationImage_eq_full_preimage χ R hχ hfaithful B hB)
  refine ⟨P', ?_, ?_⟩
  · change P.pair.alpha.field = ⊥
    have he : P.pair.alpha.character ∘ f = ((selectedLower χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs) : _ → ℂ) := funext hf
    have hh := characterField_comp_eq_of_surjective P.pair.alpha.character f f.surjective
    rw [he] at hh
    exact hh.symm.trans hβrat
  · change P.pair.alpha.degree = 2
    have he := hf 1
    rw [map_one, OrdinaryIrreducibleCharacter.character_one, Irr.apply_one, hβdegree] at he
    exact_mod_cast he

end Core

section Ordinary
variable {T : Type} [Group T] [Finite T] [Group.IsPerfect T]

/-- Literal `fin:twice-odd`, retaining the original ordinary character and
the full inverse image of the prescribed outer two-subgroup. -/
theorem source_twice_odd
    (hdegree : TwiceOddRestrictionDegreesR2.OrdinaryDegreeDividesOrderInput)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
    (hZ : Nat.card (Subgroup.center T) = 2)
    (ρ : OrdinaryIrreducibleCharacter T)
    (hfaithful : Function.Injective ρ.representation) (hrational : ρ.field = ⊥)
    (s : ℕ) (hs : Odd s) (hsize : ρ.degree = 2 * s)
    (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))
    (hB : B ≤ ρ.automorphismStabilizer.map (outerAutomorphismMap T))
    (hBtwo : IsPGroup 2 B) :
    ∃ P : CyclotomicMatchedPairRealization T ρ (B.comap (outerAutomorphismMap T)),
      P.pair.alpha.field = ⊥ ∧ P.pair.alpha.degree = 2 := by
  let : Representation.IsIrreducible ρ.representation := ρ.irreducible
  let : Nonempty (Fin ρ.dimension) := ⟨⟨0, ρ.degree_pos⟩⟩
  let χ := Irr.ofOrdinary ρ
  let R := ρ.representation
  have hχ : ∀ t, R.character t = χ t := fun _ => rfl
  have hχrat : χ.field = ⊥ := by simpa only [χ, Irr.field_ofOrdinary] using hrational
  have hd : Module.finrank ℂ (Fin ρ.dimension → ℂ) = 2 * s := by simpa using hsize
  have hstab : SelectorStabilizerGeometryR2.automorphisms χ = ρ.automorphismStabilizer := by
    ext a
    exact Irr.automorphism_eq_self_iff a (Irr.ofOrdinary ρ)
  have hB' : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T) := by
    rwa [hstab]
  obtain ⟨P, hrat, hdeg⟩ := exists_matched_pair χ R hχ hfaithful B hdegree
    (hBrauer (normalSylow χ R hχ hfaithful B)) hχrat hZ s hd hs hB' hBtwo
    (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _)
  have ht (t : T) : χ.realization.character t = ρ.character ((MulEquiv.refl T) t) :=
    congrFun χ.realization_character t
  have ha : (B.comap (outerAutomorphismMap T)).map
      (MulAut.congr (MulEquiv.refl T)).toMonoidHom = B.comap (outerAutomorphismMap T) := by
    change (B.comap (outerAutomorphismMap T)).map (MonoidHom.id _) = _
    exact Subgroup.map_id _
  exact ⟨P.originalCoordinates (MulEquiv.refl T) ρ _ ht ha, hrat, hdeg⟩

end Ordinary
end Feit.SourceTwiceOddDegreeR2
