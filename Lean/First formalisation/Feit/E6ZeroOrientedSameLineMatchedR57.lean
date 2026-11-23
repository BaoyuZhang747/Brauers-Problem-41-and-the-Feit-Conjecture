import Feit.E6ZeroOrientedFullActorR57
import Feit.E6ZeroOrientedAmbientReturnsR57
import Feit.E6ZeroLineReturnInputsR55
import Feit.E6ZeroSameLineMatchedR55
import Feit.E6LiteralNormalRestrictionR44

/-! Attach the SAME oriented upper and constructed lower line to the actual
simple subgroup and perfect cover. Literal lower values derive its field and
canonical coefficient identity; quotient generation supplies the supplement.
The actual simple trace derives irreducibility, and cubic graph duality with
the two-coset dictionary supplies the full actor. No second Y is chosen.
Original simple membership/diagonal cover and trace/model data remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedSameLineMatchedR57
open CyclicAutomorphismAmbient CyclicNormCarrier CyclicAutomorphismRepresentationR14
open E7DiagonalPairOriginalUpperR44 (embedded)

variable {N Q : Type} [Group N] [Fintype N] [Group Q] [Finite Q] [Group.IsPerfect Q]
  (phi : MulAut N) (S : Subgroup N)

/-- Restrict the same upper through the actual inner-diagonal character. -/
theorem upper_simple_values
    (rho : OrdinaryIrreducibleCharacter N) (chi : Irr S)
    (hrestrict : ∀ s : S, rho.character (s : N) = chi s)
    (X : CharacterExtensions (normal phi) (embedded phi rho)) :
    ∀ s : S, X.val (SemidirectProduct.inl (s : N)) = chi s := by
  intro s
  have hx := X.property (normalEquiv phi (s : N))
  have hx' : X.val ((normalEquiv phi (s : N) : normal phi) : Ambient phi) =
      rho.character ((normalEquiv phi).symm (normalEquiv phi (s : N))) := hx
  rw [MulEquiv.symm_apply_apply] at hx'
  exact hx'.trans (hrestrict s)

/-- The existing Y yields the original full-cover matched realization. -/
theorem from_same_line
    [(E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S).Normal]
    (rho : OrdinaryIrreducibleCharacter N) (chi : Irr S)
    (hrestrict : ∀ s : S, rho.character (s : N) = chi s)
    (hfield : chi.field = cyclotomicField 3)
    (X : CharacterExtensions (normal phi) (embedded phi rho))
    (L Delta : Subgroup (Ambient phi)) [IsMulCommutative L] [IsMulCommutative Delta]
    (hLS : L ≤ E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S)
    (hDelta : Delta ≤ normal phi)
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : Ambient phi) (d : Ambient phi))
    (hSDDelta : E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S ⊔
      Delta = normal phi)
    (hnoncomm : ¬ IsMulCommutative
      (E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S))
    (g : N)
    (hHD : carrier (L ⊔ Delta) (⟨g,generatorAut phi⟩ : Ambient phi) ⊓ normal phi = L ⊔ Delta)
    (lam : L →* ℂˣ) (beta : (L ⊔ Delta : Subgroup (Ambient phi)) →* ℂˣ)
    (Y : carrier (L ⊔ Delta) (⟨g,generatorAut phi⟩ : Ambient phi) →* ℂˣ)
    (hYB : ∀ c : (L ⊔ Delta : Subgroup (Ambient phi)),
      Y (Subgroup.inclusion (le_carrier (L ⊔ Delta) (⟨g,generatorAut phi⟩ : Ambient phi)) c) = beta c)
    (hbeta : ∀ l : L, beta (Subgroup.inclusion le_sup_left l) = lam l)
    (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (htheta : (embedded phi rho).field ≤ K)
    (hLambda : characterField (fun l => (lam l : ℂ)) = K)
    (hbetaField : characterField (fun c => (beta c : ℂ)) = K)
    (hXE : X.val.field ≤ E)
    (t : cyclotomicClosureˣ) (htE : (t : ℂ) ∈ E)
    (hYh : Y (CyclicNormCarrier.generator (L ⊔ Delta) (⟨g,generatorAut phi⟩ : Ambient phi)) =
      Units.map cyclotomicClosure.subtype.toMonoidHom t)
    (hA : BrauerRealisationInput (Ambient phi))
    (hH : BrauerRealisationInput (carrier (L ⊔ Delta) (⟨g,generatorAut phi⟩ : Ambient phi)))
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hgen : Subgroup.zpowers (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : CyclicNormExtensionReturns.returnLine (normal phi) (embedded phi rho) X
      K (hKE.trans hE) htheta hA tau (QuotientGroup.mk' (normal phi) (generatorElement phi)) =
      CyclotomicKummerCocycle.complexRatio t tau.val)
    (j : Ambient phi →* MulAut S) (hj : Function.Injective j)
    (hconj : ∀ b s, SemidirectProduct.inl ((j b s : S) : N) =
      b * SemidirectProduct.inl (s : N) * b⁻¹)
    (gamma : MulAut S) (hdual : ∀ s, chi (gamma s) = star (chi s))
    (hform : ∀ a : MulAut S, ∃ b : Ambient phi, a = j b ∨ a = j b * gamma)
    (pi : Q →* S) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = chi (pi q))
    (lift : Ambient phi →* MulAut Q) (hlift : ∀ b q, pi (lift b q) = j b (pi q))
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ P : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  let SA := E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S
  let h : Ambient phi := ⟨g,generatorAut phi⟩
  let H := carrier (L ⊔ Delta) h
  let i : S →* Ambient phi := SemidirectProduct.inl.comp S.subtype
  have hi : Function.Injective i := SemidirectProduct.inl_injective.comp Subtype.val_injective
  have hv := upper_simple_values phi S rho chi hrestrict X
  have hinner := E6ZeroOrbitFullActorR57.inner_action i hi j hconj
  have hrange := E6ZeroOrientedFullActorR57.full_stabilizer_range
    i j hconj chi X.val hv hfield gamma hdual hform
  have hSD : SA ≤ normal phi := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := Subgroup.mem_map.mp hz
    exact (normalEquiv phi n).property
  have hSi : i.range = SA := by
    ext z
    constructor
    · rintro ⟨s,rfl⟩
      exact Subgroup.mem_map.mpr ⟨s,s.property,rfl⟩
    · intro hz
      obtain ⟨s,hs,rfl⟩ := Subgroup.mem_map.mp hz
      exact ⟨⟨s,hs⟩,rfl⟩
  have hh : QuotientGroup.mk' (normal phi) h =
      QuotientGroup.mk' (normal phi) (generatorElement phi) :=
    (quotientEquiv phi).injective rfl
  have hquot : Subgroup.zpowers (QuotientGroup.mk' (normal phi) h) = ⊤ := by
    rw [hh]
    apply top_unique
    intro x _
    exact generator_spans phi x
  have hDH : normal phi ⊔ H = ⊤ := ambient_cover (normal phi) (L ⊔ Delta) h hquot
  obtain ⟨hYE,hfirst⟩ := E6ZeroLineReturnInputsR55.twisted_line_inputs
    (normal phi) (embedded phi rho) X K E hKE hE htheta hA
    (L ⊔ Delta) (sup_le (hLS.trans hSD) hDelta) (generatorElement phi) h hh
    beta t Y hYB hYh (le_of_eq hbetaField) htE tau hphase
  have hv' : ∀ s, X.val (i s) = chi.realization.character s := by
    intro s
    change X.val (SemidirectProduct.inl (s : N)) = chi.realization.character s
    rw [Irr.realization_character]
    exact hv s
  have hinflate' : ∀ q, chiQ.character q = chi.realization.character (pi q) := by
    simpa only [Irr.realization_character] using hinflate
  have hirr := E6LiteralNormalRestrictionR44.upper_restriction_irreducible
    (Subgroup.zpowers phi).subtype S X.val chi.realization hv'
  exact E6ZeroSameLineMatchedR55.from_same_line SA (normal phi) H L Delta
    hSD hLS hc (le_carrier (L ⊔ Delta) h) hHD hSDDelta hDH hnoncomm
    lam beta Y hYB hbeta (hbetaField.trans hLambda.symm)
    (embedded phi rho) X K E hKE hE htheta hLambda hXE hYE hA hH tau hgen hfirst
    pi hpi hker chiQ chi.realization hinflate' j hj hrange lift hlift i hinner hSi
    hirr hv' hBB hBU

end Feit.E6ZeroOrientedSameLineMatchedR57
