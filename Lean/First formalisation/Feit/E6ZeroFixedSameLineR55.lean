import Feit.E6ZeroFixedCharacterActorR55
import Feit.E6ZeroSameLineMatchedR55

/-! Original diagonal-fixed ZERO integration, with the SAME upper X and lower Y.
The original covering character supplies its descended simple character.
R2's sameOriginalExtension only forgets the odd middle level: its Irr is X.val.
The lower caller uses normalN(phi), not middleL(phi), so its S/Delta cover
and quotient return refer to the original inner-diagonal point group.
Normal trace, irreducibility, inflation and the stabilizer range are derived.
The actual pinned quotient/action, selected rho/alpha/X, lower geometry and
one-generator phase remain original internal applicability data. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroFixedSameLineR55
open AbelianTwoSemidirectGeometry E6LiteralNormalRestrictionR44
open E6ZeroFixedCharacterActorR55

variable {Q D O P : Type} [Group Q] [Group D] [Group O] [Group P]
  [Finite Q] [Group.IsPerfect Q] [Finite D] [Finite O] [Finite P]
  [IsCyclic O] [IsMulCommutative P]
  (S : Subgroup D) [S.Normal] (phi : O × P →* MulAut D)

/-- The actual natural conjugation preserves the literal embedded simple group. -/
theorem embedded_normal
    (j : Ambient phi →* MulAut S)
    (hconj : ∀ a s, SemidirectProduct.inl ((j a s : S) : D) =
      a * SemidirectProduct.inl (s : D) * a⁻¹) :
    (embedded phi S).Normal := by
  constructor
  intro x hx a
  obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.mp hx
  exact Subgroup.mem_map.mpr ⟨(j a ⟨s, hs⟩ : D),
    (j a ⟨s, hs⟩).property, hconj a ⟨s, hs⟩⟩

/-- The original rational rho gives the base-field prerequisite for its
literal embedded character; no additional field-containment output is input. -/
theorem rational_base_bound (rho : Irr D) (hrational : rho.field = ⊥)
    (K : IntermediateField ℚ ℂ) : (bottomCharacter phi rho).field ≤ K := by
  rw [bottomCharacter_field, hrational]
  exact bot_le

/-- Replace the lower caller's independent trace/irreducibility/stabilizer
inputs by consequences of the SAME prescribed covering character and X.
The supplied Y is used once, unchanged, by the existing common-return proof. -/
theorem from_same_line
    (pi : Q →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center Q)
    (chi : OrdinaryIrreducibleCharacter Q) (hcentral : chi.centralCharacter = 1)
    (rho : CharacterExtensions S (Irr.ofOrdinary (simpleCharacter S pi hpi hker chi hcentral)))
    (hrational : rho.val.field = ⊥)
    (alpha : Irr (D ⋊[oddAction phi] O))
    (halpha : ∀ d : D, alpha (SemidirectProduct.inl d) = rho.val d)
    (X : CharacterExtensions (middleL phi) (middleCharacter phi alpha))
    (H L Delta : Subgroup (Ambient phi))
    [IsMulCommutative L] [IsMulCommutative Delta]
    (hLS : L ≤ embedded phi S)
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : Ambient phi) (d : Ambient phi))
    (hCH : L ⊔ Delta ≤ H) (hHD : H ⊓ normalN phi = L ⊔ Delta)
    (hSDDelta : embedded phi S ⊔ Delta = normalN phi)
    (hDH : normalN phi ⊔ H = ⊤)
    (hnoncomm : ¬ IsMulCommutative (embedded phi S))
    (lam : L →* ℂˣ) (beta : (L ⊔ Delta : Subgroup (Ambient phi)) →* ℂˣ)
    (Y : H →* ℂˣ)
    (hY : ∀ c : (L ⊔ Delta : Subgroup (Ambient phi)),
      Y (Subgroup.inclusion hCH c) = beta c)
    (hbeta : ∀ l : L, beta (Subgroup.inclusion le_sup_left l) = lam l)
    (hbetaField : characterField (fun c => (beta c : ℂ)) =
      characterField (fun l => (lam l : ℂ)))
    (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (hLambda : characterField (fun l => (lam l : ℂ)) = K)
    (hXE : X.val.field ≤ E) (hYE : characterField (fun h => (Y h : ℂ)) ≤ E)
    (hA : BrauerRealisationInput (Ambient phi)) (hH : BrauerRealisationInput H)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hgen : Subgroup.zpowers (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : LinearCharacterGalois.coefficient tau.val Y =
      ((CyclicNormExtensionReturns.returnLine (normalN phi) (bottomCharacter phi rho.val)
        (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha)
        K (hKE.trans hE) (rational_base_bound phi rho.val hrational K) hA tau).comp
          ((QuotientGroup.mk' (normalN phi)).comp H.subtype)) * Y)
    (j : Ambient phi →* MulAut S) (hj : Function.Injective j)
    (hjsurj : Function.Surjective j)
    (hconj : ∀ a s, SemidirectProduct.inl ((j a s : S) : D) =
      a * SemidirectProduct.inl (s : D) * a⁻¹)
    (lift : Ambient phi →* MulAut Q)
    (hlift : ∀ a q, pi (lift a q) = j a (pi q))
    (hBB : BrauerRealisationInput chi.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chi.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ R : CyclotomicMatchedPairRealization Q chi chi.automorphismStabilizer,
      R.pair.alpha.field = K ∧ R.pair.alpha.degree = 1 := by
  letI : (embedded phi S).Normal := embedded_normal S phi j hconj
  let i : S →* Ambient phi := SemidirectProduct.inl.comp S.subtype
  have hiinj : Function.Injective i :=
    SemidirectProduct.inl_injective.comp Subtype.val_injective
  have hi (s : S) : j (i s) = MulAut.conj s := by
    apply MulEquiv.ext
    intro t
    apply hiinj
    calc
      i (j (i s) t) = i s * i t * (i s)⁻¹ := hconj _ _
      _ = i (MulAut.conj s t) := by simp only [MulAut.conj_apply, map_mul, map_inv]
  have hSi : i.range = embedded phi S := by
    ext a
    constructor
    · rintro ⟨s, rfl⟩
      exact Subgroup.mem_map.mpr ⟨s, s.property, rfl⟩
    · intro ha
      obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.mp ha
      exact ⟨⟨s, hs⟩, rfl⟩
  have hSD : embedded phi S ≤ normalN phi := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.mp ha
    rfl
  have hv := same_upper_normal_values S pi hpi hker chi hcentral phi rho alpha halpha X
  have hX := same_upper_normal_irreducible S pi hpi hker chi hcentral phi rho alpha halpha X
  have hrange := same_upper_actor_range S pi hpi hker chi hcentral phi rho alpha halpha X
    j hjsurj hconj
  exact E6ZeroSameLineMatchedR55.from_same_line
    (embedded phi S) (normalN phi) H L Delta hSD hLS hc hCH hHD hSDDelta hDH
    hnoncomm lam beta Y hY hbeta hbetaField
    (bottomCharacter phi rho.val)
    (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha)
    K E hKE hE (rational_base_bound phi rho.val hrational K)
    hLambda hXE hYE hA hH tau hgen hphase
    pi hpi hker chi (simpleCharacter S pi hpi hker chi hcentral)
    (fun q => (simpleCharacter_apply S pi hpi hker chi hcentral q).symm)
    j hj hrange lift hlift i hi hSi hX hv hBB hBU

end Feit.E6ZeroFixedSameLineR55
