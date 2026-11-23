import Feit.G2OriginalIsolatedOddR29

/-! The odd-period branch of `exc:f4-isolated-field`, for isolated orders
three and four. This reuses the retained native odd-duality and pure-field
complement constructions. Rationality and field invariance are explicit
arguments to be derived from the SAME original Jordan/source attachment;
they are not newly declared published inputs. Faithfulness is for the actual
field semidirect action, not an identification with the entire automorphism
group, so the characteristic-two unequal-label branch is not widened. -/
noncomputable section
namespace Feit.F4IsolatedNonsplitFieldR34
set_option Elab.async false
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open G2OriginalScalarComplementR28

/-- A nonsplit order-four parameter forces the same field period to be odd. -/
theorem odd_of_power_mod_four (p f : ℕ) (hq : p ^ f % 4 = 3) : Odd f := by
  rcases Nat.even_or_odd f with he | ho
  · obtain ⟨k, hk⟩ := he
    have hb : p ^ k % 4 < 4 := Nat.mod_lt _ (by decide)
    have hc : p ^ k % 4 = 0 ∨ p ^ k % 4 = 1 ∨
        p ^ k % 4 = 2 ∨ p ^ k % 4 = 3 := by omega
    rw [hk, pow_add, Nat.mul_mod] at hq
    rcases hc with h | h | h | h <;> norm_num [h] at hq
  · exact ho

/-- Both nonsplit isolated orders use the manuscript's odd-duality branch. -/
theorem odd_of_nonsplit (p f d : ℕ) (hd : d = 3 ∨ d = 4)
    (hq : p ^ f % d = d - 1) : Odd f := by
  rcases hd with rfl | rfl
  · exact G2OriginalIsolatedOddR29.odd_of_power_mod_three p f hq
  · exact odd_of_power_mod_four p f hq

variable {S : Type*} [Group S] [Fintype S] [Nontrivial S]
  (phi : MulAut S) (p f d : ℕ) (horder : orderOf phi = f)
  (hfaithful : Function.Injective (CyclicLiftSourceTransportR14.action phi))
  (chi : Irr S) (hRat : ∀ g : S, ∃ c : ℚ, chi g = (c : ℂ))
  (hinv : ∀ g : S, chi (phi g) = chi g)
  (hBA : BrauerRealisationInput (Ambient phi))
  (hBH : BrauerRealisationInput (outer phi))

include horder hfaithful hRat hinv hBA hBH in
/-- For the same original nonsplit character, construct a rational extension
and a matched realization for the literal field-action image. The lower
character is trivial; neither an extension nor a matched pair is assumed. -/
theorem exists_original_nonsplit_field
    (hd : d = 3 ∨ d = 4) (hq : p ^ f % d = d - 1) :
    ∃ U : Irr (Ambient phi),
      (∀ g : S, U (SemidirectProduct.inl g) = chi g) ∧ U.field = ⊥ ∧
      ∃ Q : CyclotomicMatchedPairRealization S chi.realization
          (CyclicLiftSourceTransportR14.action phi).range,
        Q.pair.alpha.field = ⊥ := by
  classical
  have hfield : chi.field = ⊥ := by
    apply le_antisymm ?_ bot_le
    apply characterField_le_iff.mpr
    intro g
    obtain ⟨c, hc⟩ := hRat g
    rw [hc]
    exact (⊥ : IntermediateField ℚ ℂ).algebraMap_mem c
  have hodd : Odd (Nat.card (Ambient phi ⧸ normal phi)) := by
    rw [quotient_card, horder]
    exact odd_of_nonsplit p f d hd hq
  have hreal : ∀ n : normal phi,
      star (normalCharacter phi chi n) = normalCharacter phi chi n := by
    intro n
    obtain ⟨c, hc⟩ := hRat ((normalEquiv phi).symm n)
    rw [normalCharacter_apply, hc]
    simp
  obtain ⟨U, _hUreal, hUfield, _hUunique⟩ :=
    CharacterExtensions.unique_real_extension (normal phi) (normalCharacter phi chi)
      hodd hBA (normalCharacter_invariant phi chi hinv) hreal
  have hUnormal : ∀ g : S, U.val (SemidirectProduct.inl g) = chi g := by
    intro g
    simpa only [normalEquiv_val, normalCharacter_apply, MulEquiv.symm_apply_apply]
      using U.property (normalEquiv phi g)
  have hUbot : U.val.field = ⊥ :=
    hUfield.trans ((normalCharacter_field phi chi).trans hfield)
  have hUrat : ∀ g, ∃ c : ℚ, U.val g = (c : ℂ) := by
    intro g
    have hv : U.val g ∈ U.val.field := mem_characterField (U.val : Ambient phi → ℂ) g
    rw [hUbot] at hv
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hv
    exact ⟨c, by simpa using hc.symm⟩
  have hcentral : Subgroup.centralizer (normal phi : Set (Ambient phi)) = ⊥ := by
    rw [← conjugationAction_ker, MonoidHom.ker_eq_bot_iff]
    intro x y h
    apply hfaithful
    exact congrArg (MulAut.congr (normalEquiv phi).symm) h
  have hImage : (conjugationImage (normal phi)).map
      (MulAut.congr (normalEquiv phi).symm).toMonoidHom =
        (CyclicLiftSourceTransportR14.action phi).range := by
    rw [← MonoidHom.range_comp]
    rfl
  let geo := geometry phi hcentral
  let Q := G2OriginalScalarMatchedPairR28.realization phi chi U.val hUnormal hUrat
    geo hcentral hBA hBH (CyclicLiftSourceTransportR14.action phi).range hImage
  refine ⟨U.val, hUnormal, hUbot, Q, ?_⟩
  exact G2OriginalScalarMatchedPairR28.realization_lower_field phi chi U.val
    hUnormal hUrat geo hcentral hBA hBH
    (CyclicLiftSourceTransportR14.action phi).range hImage

end Feit.F4IsolatedNonsplitFieldR34
