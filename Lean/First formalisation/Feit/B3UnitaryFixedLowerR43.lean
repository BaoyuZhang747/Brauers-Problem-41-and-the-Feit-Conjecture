import Feit.FiniteCyclicFixedFields
import Feit.CyclicNormSplitQuotient
import Feit.CyclicNormCarrierLine
import Feit.CyclotomicMatchedPullback

/-!
The original deduction in current `b3_small_rank.tex`, lines 721--723 and
787--798. A proper lower subgroup fixed pointwise by the prescribed field
complement and its actual line suffice: the trivial extension, its unchanged
field, the matched geometry, and fixed-model common returns are constructed.
The final theorem uses the literal map from the original covering ambient;
it does not replace that ambient by the larger central-inflation construction.

The construction of the three lower subgroups (lines 725--785), and the
identification of the full character stabilizer, are separate obligations.
No matched-pair, matrix-return, or scalar-action conclusion is an input here.
-/

noncomputable section
namespace Feit.B3UnitaryFixedLowerR43

open CyclicNormCarrier

variable {A : Type*} [Group A] [Finite A]
  (N M : Subgroup A) [N.Normal] (phi : A)
  (hcomp : N.IsComplement' (Subgroup.zpowers phi))
  (hMN : M ≤ N) (hfix : phi ∈ Subgroup.centralizer (M : Set A))
  (beta : M →* ℂˣ)

include hcomp in
theorem complement_power_one : phi ^ period N phi = 1 := by
  rw [period, split_quotient_order N phi hcomp]
  exact pow_orderOf_eq_one phi

include hcomp in
theorem complement_power_mem : phi ^ period N phi ∈ M := by
  rw [complement_power_one N phi hcomp]
  exact M.one_mem

theorem line_power_one : (1 : ℂˣ) ^ period N phi =
    beta ⟨phi ^ period N phi, complement_power_mem N M phi hcomp⟩ := by
  have he : (⟨phi ^ period N phi, complement_power_mem N M phi hcomp⟩ : M) = 1 :=
    Subtype.ext (complement_power_one N phi hcomp)
  rw [he, map_one, one_pow]

/-- The same lower line extended with value one on the actual field element. -/
def extension : carrier M phi →* ℂˣ :=
  line N M phi hMN hfix (complement_power_mem N M phi hcomp) beta 1
    (line_power_one N M phi hcomp beta)

theorem extension_subgroup (m : M) :
    extension N M phi hcomp hMN hfix beta
      (Subgroup.inclusion (le_carrier M phi) m) = beta m :=
  line_subgroup N M phi hMN hfix (complement_power_mem N M phi hcomp) beta 1
    (line_power_one N M phi hcomp beta) m

theorem extension_generator :
    extension N M phi hcomp hMN hfix beta (generator M phi) = 1 :=
  line_generator N M phi hMN hfix (complement_power_mem N M phi hcomp) beta 1
    (line_power_one N M phi hcomp beta)

/-- Every extended value is an original lower value; no field of realization
claim is substituted for this equality of character fields. -/
theorem extension_field :
    characterField (fun h => (extension N M phi hcomp hMN hfix beta h : ℂ)) =
      characterField (fun m => (beta m : ℂ)) := by
  apply le_antisymm
  · apply characterField_le_iff.mpr
    intro h
    obtain ⟨m, k, he⟩ := exists_zpow M phi hfix h
    have hh : h = (Subgroup.inclusion (le_carrier M phi) m) * (generator M phi) ^ k :=
      Subtype.ext he.symm
    rw [hh, map_mul, map_zpow, extension_subgroup, extension_generator, one_zpow, mul_one]
    exact mem_characterField (fun m => (beta m : ℂ)) m
  · apply characterField_le_iff.mpr
    intro m
    rw [← extension_subgroup N M phi hcomp hMN hfix beta m]
    exact mem_characterField _ (Subgroup.inclusion (le_carrier M phi) m)

include hcomp hMN hfix in
theorem lower_intersection : N ⊓ carrier M phi = M := by
  rw [inf_comm]
  exact intersection N M phi hMN hfix (complement_power_mem N M phi hcomp)

include hcomp in
theorem lower_cover : N ⊔ carrier M phi = ⊤ :=
  ambient_cover N M phi (split_quotient_generator N phi hcomp)

def normalEquiv : (N ⊓ carrier M phi : Subgroup A) ≃* M :=
  MulEquiv.subgroupCongr (lower_intersection N M phi hcomp hMN hfix)

def alpha : OrdinaryIrreducibleCharacter (N ⊓ carrier M phi : Subgroup A) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter
    (beta.comp (normalEquiv N M phi hcomp hMN hfix).toMonoidHom)

theorem alpha_field : (alpha N M phi hcomp hMN hfix beta).field =
    characterField (fun m => (beta m : ℂ)) := by
  change characterField (alpha N M phi hcomp hMN hfix beta).character = _
  have he : (alpha N M phi hcomp hMN hfix beta).character =
      (fun m => (beta m : ℂ)) ∘ normalEquiv N M phi hcomp hMN hfix := by
    funext m
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ m
  rw [he, characterField_comp_eq_of_surjective _ _
    (normalEquiv N M phi hcomp hMN hfix).surjective]

def geometry (hproper : M < N)
    (hcentral : Subgroup.centralizer (N : Set A) = ⊥) :
    MatchedPairGeometry N (carrier M phi) where
  normal := inferInstance
  centralizer_le := by rw [hcentral]; exact bot_le
  factor := by
    intro a
    have ha : a ∈ N ⊔ carrier M phi := by rw [lower_cover N M phi hcomp]; trivial
    obtain ⟨n, hn, h, hh, he⟩ := Subgroup.mem_sup_of_normal_left.mp ha
    exact ⟨⟨n, hn⟩, ⟨h, hh⟩, he.symm⟩
  lower_proper := by rw [lower_intersection N M phi hcomp hMN hfix]; exact hproper

variable (rho : OrdinaryIrreducibleCharacter N)
  (X : CharacterExtensions N (Irr.ofOrdinary rho))
  {r : ℕ} (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
  (hR : ∀ a : A, (R.character a : ℂ) = X a)
  (hXField : X.val.field ≤ characterField (fun m => (beta m : ℂ)))

include hR hXField in
/-- The original two fixed representations return with the literal trivial
quotient line. The lower representation and its basis do not depend on sigma. -/
theorem fixed_returns
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hSigma : FixesFieldInCyclotomicClosure
      (characterField (fun m => (beta m : ℂ))) sigma) :
    ∃ Q : CyclotomicCommonReturn N (carrier M phi) R
      (CyclotomicLinearCharacter.representation
        (extension N M phi hcomp hMN hfix beta)) sigma,
      Q.returnCharacter = 1 := by
  exact CyclotomicFixedReturns.commonReturn N (Irr.ofOrdinary rho) X R hR
    (carrier M phi) (extension N M phi hcomp hMN hfix beta)
    (characterField (fun m => (beta m : ℂ))) hXField
    (extension_field N M phi hcomp hMN hfix beta).le sigma hSigma

/-- The manuscript's sufficiency claim on the actual centreless cyclic
ambient, keeping the prescribed upper model unchanged. -/
def matchedPair (hproper : M < N)
    (hcentral : Subgroup.centralizer (N : Set A) = ⊥) :
    CyclotomicMatchedPairData N (carrier M phi) rho (conjugationImage N) := by
  let geo := geometry N M phi hcomp hMN hfix hproper hcentral
  let Y := extension N M phi hcomp hMN hfix beta
  refine cyclotomicMatchedPairOfRepresentations N (carrier M phi) rho
    (alpha N M phi hcomp hMN hfix beta) geo R
    (CyclotomicLinearCharacter.representation Y)
    (fun n => (hR n).trans (X.property n)) ?_
    (1 : Subgroup.centralizer (N : Set A) →* cyclotomicClosureˣ) ?_ ?_ ?_
  · intro m
    rw [CyclotomicLinearCharacter.character_coe]
    have he := extension_subgroup N M phi hcomp hMN hfix beta
      (normalEquiv N M phi hcomp hMN hfix m)
    change Y ⟨m, m.property.2⟩ = beta (normalEquiv N M phi hcomp hMN hfix m) at he
    exact (congrArg (fun z : ℂˣ => (z : ℂ)) he).trans
      (OrdinaryIrreducibleCharacter.ofLinearCharacter_character
        (beta.comp (normalEquiv N M phi hcomp hMN hfix).toMonoidHom) m).symm
  · intro d v
    have hd : d.val = 1 := Subgroup.mem_bot.mp (hcentral ▸ d.property)
    change R d.val v = (1 : cyclotomicClosure) • v
    rw [hd, map_one]
    simp only [Module.End.one_apply, one_smul]
  · intro d v
    have hd : d.val = 1 := Subgroup.mem_bot.mp (hcentral ▸ d.property)
    have hd' : (⟨d.val, geo.centralizer_le d.property⟩ : carrier M phi) = 1 := Subtype.ext hd
    change CyclotomicLinearCharacter.representation Y
      ⟨d.val, geo.centralizer_le d.property⟩ v = (1 : cyclotomicClosure) • v
    rw [hd', map_one]
    simp only [Module.End.one_apply, one_smul]
  · intro sigma hSigma
    obtain ⟨Q, _⟩ := fixed_returns N M phi hcomp hMN hfix beta rho X R hR hXField sigma
      (by simpa only [alpha_field] using hSigma)
    exact ⟨Q⟩

theorem matchedPair_alpha_field (hproper : M < N)
    (hcentral : Subgroup.centralizer (N : Set A) = ⊥) :
    (matchedPair N M phi hcomp hMN hfix beta rho X R hR hXField hproper hcentral).alpha.field =
      characterField (fun m => (beta m : ℂ)) :=
  alpha_field N M phi hcomp hMN hfix beta

include hcomp hMN hfix hR hXField in
/-- Pull back through the actual covering ambient map. Surjectivity only on
the normal group is needed. The original upper model is its literal composite
and the lower character field is unchanged. -/
theorem exists_original_pullback
    (hproper : M < N) (hcentral : Subgroup.centralizer (N : Set A) = ⊥)
    {E : Type*} [Group E] [Finite E]
    (pi : E →* A) (L : Subgroup E) [L.Normal]
    (hLN : L ≤ N.comap pi)
    (hsurj : Function.Surjective (MatchedSurjectivePullback.normalMap pi L N hLN)) :
    ∃ P : CyclotomicMatchedPairData L ((carrier M phi).comap pi)
      (rho.pullback (MatchedSurjectivePullback.normalMap pi L N hLN) hsurj)
      (conjugationImage L),
      P.alpha.field = characterField (fun m => (beta m : ℂ)) ∧
      P.upperDimension = r ∧ HEq P.upper (R.comp pi) ∧ P.lowerDimension = 1 := by
  let P0 := matchedPair N M phi hcomp hMN hfix beta rho X R hR hXField hproper hcentral
  let P := CyclotomicMatchedPullback.matchedPair pi L hLN P0 hsurj
  refine ⟨P, ?_, rfl, HEq.rfl, rfl⟩
  exact (CyclotomicMatchedPullback.matchedPair_alpha_field pi L hLN P0 hsurj).trans
    (matchedPair_alpha_field N M phi hcomp hMN hfix beta rho X R hR hXField hproper hcentral)

end Feit.B3UnitaryFixedLowerR43
