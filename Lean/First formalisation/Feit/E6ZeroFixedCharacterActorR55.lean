import Feit.CentralCharacter
import Feit.ComponentQuotientDescent
import Feit.E6SameUpperFullActorR44
import Feit.SourceAbelianTwoTheoremR2

/-! ZERO's rational diagonal-fixed branch on the SAME original character.
Q is the perfect covering group; D is the inner-diagonal point group and
S is its actual simple image. Central triviality constructs the descended
character on S on the same coordinate space. The selected odd-duality
extension rho and the selected R2 alpha/X give the exact normal trace, so
normal irreducibility and the full covering actor are consequences.
The actual central quotient, natural action/lift and rho/alpha/X population
remain original internal inputs. This is NOT the length-three orbit branch:
its S semidirect E has only the character stabilizer as image, not all Aut(S).
No new upper/lower choice or alteration of the phase/Lang construction occurs. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroFixedCharacterActorR55
open AbelianTwoSemidirectGeometry CentralInflationGeometryR11

variable {Q D O P : Type} [Group Q] [Group D] [Group O] [Group P]
  (S : Subgroup D) (pi : Q →* S)
  (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center Q)
  (chi : OrdinaryIrreducibleCharacter Q) (hcentral : chi.centralCharacter = 1)

include hker hcentral in
/-- The ZERO central-character hypothesis gives the actual matrix kernel. -/
theorem central_kernel_le : pi.ker ≤ chi.representation.ker := by
  intro q hq
  have hz : q ∈ Subgroup.center Q := hker ▸ hq
  change chi.representation q = 1
  apply (chi.centralCharacter_eq_one_iff ⟨q,hz⟩).mp
  rw [hcentral]
  rfl

/-- The character on the actual simple image, on the original coordinates. -/
def simpleCharacter : OrdinaryIrreducibleCharacter S :=
  chi.descend pi hpi (central_kernel_le S pi hker chi hcentral)

theorem simpleCharacter_apply (q : Q) :
    (simpleCharacter S pi hpi hker chi hcentral).character (pi q) = chi.character q :=
  chi.descend_character_apply pi hpi (central_kernel_le S pi hker chi hcentral) q

theorem simpleCharacter_field :
    (simpleCharacter S pi hpi hker chi hcentral).field = chi.field :=
  chi.descend_field pi hpi (central_kernel_le S pi hker chi hcentral)

variable [Finite Q] [Group.IsPerfect Q] [Finite D] [Finite O] [Finite P]
  [IsCyclic O] [IsMulCommutative P] [S.Normal]
  (phi : O × P →* MulAut D)
  (rho : CharacterExtensions S (Irr.ofOrdinary (simpleCharacter S pi hpi hker chi hcentral)))
  (alpha : Irr (D ⋊[oddAction phi] O))
  (halpha : ∀ d : D, alpha (SemidirectProduct.inl d) = rho.val d)
  (X : CharacterExtensions (middleL phi) (middleCharacter phi alpha))

include rho halpha X

/-- Both restriction steps use the SAME chosen rho, alpha and X. -/
theorem same_upper_normal_values (s : S) :
    X.val (SemidirectProduct.inl (s : D)) =
      (simpleCharacter S pi hpi hker chi hcentral).character s := by
  have hx := (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha).property
    (normalEquiv phi (s : D))
  have hnormal : X.val (SemidirectProduct.inl (s : D)) = rho.val (s : D) := by
    have hx' : X.val ((normalEquiv phi (s : D)) : Ambient phi) = rho.val (s : D) := by
      simpa only [SourceAbelianTwoTheoremR2.sameOriginalExtension_val,
        bottomCharacter_apply, MulEquiv.symm_apply_apply] using hx
    have hcoe : ((normalEquiv phi (s : D)) : Ambient phi) =
        SemidirectProduct.inl (s : D) := rfl
    exact (congrArg (fun z : Ambient phi => X.val z) hcoe).symm.trans hx'
  exact hnormal.trans (rho.property s)

/-- Derive the literal S restriction used by the unchanged lower caller. -/
theorem same_upper_normal_irreducible :
    Representation.IsIrreducible (X.val.realization.representation.comp
      (E6LiteralNormalRestrictionR44.embedded phi S).subtype) :=
  E6LiteralNormalRestrictionR44.upper_restriction_irreducible phi S X.val
    (simpleCharacter S pi hpi hker chi hcentral)
    (same_upper_normal_values S pi hpi hker chi hcentral phi rho alpha halpha X)

/-- Full Aut(S) coverage is structural ONLY in this diagonal-fixed branch.
The same upper trace derives character invariance and the exact range. -/
theorem same_upper_actor_range
    (j : Ambient phi →* MulAut S) (hjsurj : Function.Surjective j)
    (hconj : ∀ a s, SemidirectProduct.inl ((j a s : S) : D) =
      a * SemidirectProduct.inl (s : D) * a⁻¹) :
    j.range = (simpleCharacter S pi hpi hker chi hcentral).automorphismStabilizer := by
  have hv := same_upper_normal_values S pi hpi hker chi hcentral phi rho alpha halpha X
  have hfixed : (simpleCharacter S pi hpi hker chi hcentral).automorphismStabilizer = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨g,rfl⟩ := hjsurj a
    intro s
    calc
      (simpleCharacter S pi hpi hker chi hcentral).character (j g s) =
          X.val (SemidirectProduct.inl ((j g s : S) : D)) := (hv _).symm
      _ = X.val (g * SemidirectProduct.inl (s : D) * g⁻¹) := congrArg X.val (hconj g s)
      _ = X.val (SemidirectProduct.inl (s : D)) := X.val.apply_conj _ g
      _ = (simpleCharacter S pi hpi hker chi hcentral).character s := hv s
  exact (MonoidHom.range_eq_top.mpr hjsurj).trans hfixed.symm

/-- Attach the SAME covering character to its actual full stabilizer. The
natural lift and inner map are literal, while X remains the selected upper. -/
theorem fixed_full_actor
    (j : Ambient phi →* MulAut S) (hj : Function.Injective j)
    (hjsurj : Function.Surjective j)
    (hconj : ∀ a s, SemidirectProduct.inl ((j a s : S) : D) =
      a * SemidirectProduct.inl (s : D) * a⁻¹)
    (lift : Ambient phi →* MulAut Q)
    (hlift : ∀ a q, pi (lift a q) = j a (pi q)) :
    ∃ e : Ambient phi ≃* chi.automorphismStabilizer,
      (∀ a, (e a : MulAut Q) = lift a) ∧
      (∀ q : Q, e (SemidirectProduct.inl (pi q : D)) =
        ⟨MulAut.conj q, chi.inner_le_automorphismStabilizer ⟨q,rfl⟩⟩) ∧
      ∀ q : Q, X.val (e.symm
        ⟨MulAut.conj q, chi.inner_le_automorphismStabilizer ⟨q,rfl⟩⟩) = chi.character q := by
  let i : S →* Ambient phi := SemidirectProduct.inl.comp S.subtype
  have hi : Function.Injective i := SemidirectProduct.inl_injective.comp Subtype.val_injective
  have hC (q : Q) : MulAut.conj q ∈ chi.automorphismStabilizer :=
    chi.inner_le_automorphismStabilizer ⟨q,rfl⟩
  obtain ⟨e,he,_,hinner⟩ := E6SameUpperFullActorR44.exists_full_actor
    pi hpi hker chi (simpleCharacter S pi hpi hker chi hcentral)
    (fun q => (simpleCharacter_apply S pi hpi hker chi hcentral q).symm)
    i hi j hj hjsurj hconj lift hlift X.val
    (same_upper_normal_values S pi hpi hker chi hcentral phi rho alpha halpha X) hC
  refine ⟨e,he,?_,?_⟩
  · intro q
    apply e.symm.injective
    exact (e.symm_apply_apply (i (pi q))).trans (hinner q).symm
  · intro q
    have heq := congrArg (fun z : Ambient phi => X.val z) (hinner q)
    exact heq.trans ((same_upper_normal_values S pi hpi hker chi hcentral phi rho alpha halpha X (pi q)).trans
      (simpleCharacter_apply S pi hpi hker chi hcentral q))

end Feit.E6ZeroFixedCharacterActorR55
