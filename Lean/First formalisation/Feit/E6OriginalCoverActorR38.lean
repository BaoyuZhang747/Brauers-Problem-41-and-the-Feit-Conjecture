import Feit.CenterQuotientAutomorphisms
import Feit.CentralInflationTransportR34
import Feit.ComponentSourceCondition

/-! The original perfect central cover and its SAME natural actor.
Only the actual projection, character inflation and natural lift equations
are structural inputs. Existing faithful descent derives the literal full
character stabilizer; the final call preserves the supplied native X and Y. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6OriginalCoverActorR38
open CentralInflationGeometryR11 CentralInflationTransportR34

universe u
variable {N Q A : Type u} [Group N] [Group Q] [Group A]

/-- Character stabilization is equivalent under the actual central projection. -/
theorem stabilizer_descent_iff
    (pi : N →* Q) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N) (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ n, chiN.character n = chiQ.character (pi n))
    (a : MulAut N) :
    a ∈ chiN.automorphismStabilizer ↔
      CenterQuotientAutomorphisms.automorphismHom pi hpi hker a ∈
        chiQ.automorphismStabilizer := by
  constructor
  · intro ha q
    obtain ⟨n, rfl⟩ := hpi q
    rw [CenterQuotientAutomorphisms.automorphismHom_projection,
      ← hinflate, ← hinflate]
    exact ha n
  · intro ha n
    rw [hinflate, hinflate]
    rw [← CenterQuotientAutomorphisms.automorphismHom_projection pi hpi hker a n]
    exact ha (pi n)

/-- The same natural lift gives the full original character stabilizer and
maps each prescribed inner element to literal conjugation on N. -/
theorem exists_natural_actor_equiv [Group.IsPerfect N]
    (pi : N →* Q) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N) (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ n, chiN.character n = chiQ.character (pi n))
    (j : A →* MulAut Q) (hj : Function.Injective j)
    (hrange : j.range = chiQ.automorphismStabilizer)
    (lift : A →* MulAut N)
    (hlift : ∀ g n, pi (lift g n) = j g (pi n))
    (i : Q →* A) (hi : ∀ q, j (i q) = MulAut.conj q)
    (hB : ∀ n : N, MulAut.conj n ∈ chiN.automorphismStabilizer) :
    ∃ e : A ≃* chiN.automorphismStabilizer,
      (∀ g, (e g : MulAut N) = lift g) ∧
      ∀ n, e (i (pi n)) = innerMap chiN.automorphismStabilizer hB n := by
  classical
  let d := CenterQuotientAutomorphisms.automorphismHom pi hpi hker
  have hd : Function.Injective d :=
    CenterQuotientAutomorphisms.automorphismHom_injective pi hpi hker
  have hdlift (g : A) : d (lift g) = j g := by
    apply MulEquiv.ext
    intro q
    obtain ⟨n, rfl⟩ := hpi q
    exact (CenterQuotientAutomorphisms.automorphismHom_projection pi hpi hker
      (lift g) n).trans (hlift g n)
  have hmem (g : A) : lift g ∈ chiN.automorphismStabilizer := by
    apply (stabilizer_descent_iff pi hpi hker chiN chiQ hinflate (lift g)).mpr
    change d (lift g) ∈ chiQ.automorphismStabilizer
    rw [hdlift, ← hrange]
    exact ⟨g, rfl⟩
  let l : A →* chiN.automorphismStabilizer :=
    lift.codRestrict chiN.automorphismStabilizer hmem
  have hlinj : Function.Injective l := by
    intro g h heq
    apply hj
    have hv : lift g = lift h := congrArg Subtype.val heq
    exact (hdlift g).symm.trans ((congrArg d hv).trans (hdlift h))
  have hlsurj : Function.Surjective l := by
    intro a
    have hm : d (a : MulAut N) ∈ j.range := by
      rw [hrange]
      exact (stabilizer_descent_iff pi hpi hker chiN chiQ hinflate a.val).mp a.property
    obtain ⟨g, hg⟩ := hm
    refine ⟨g, ?_⟩
    apply Subtype.ext
    apply hd
    exact (hdlift g).trans hg
  let e : A ≃* chiN.automorphismStabilizer := MulEquiv.ofBijective l ⟨hlinj, hlsurj⟩
  refine ⟨e, fun _ => rfl, ?_⟩
  intro n
  apply Subtype.ext
  apply hd
  change d (lift (i (pi n))) = d (MulAut.conj n)
  rw [hdlift, hi]
  apply MulEquiv.ext
  intro q
  obtain ⟨t, rfl⟩ := hpi q
  change MulAut.conj (pi n) (pi t) =
    CenterQuotientAutomorphisms.automorphismHom pi hpi hker (MulAut.conj n) (pi t)
  rw [CenterQuotientAutomorphisms.automorphismHom_projection]
  simp only [MulAut.conj_apply, map_mul, map_inv]

/-- Materialized final application to the original N and its literal full
stabilizer. X/Y and their common return are outputs of the native E6 chain. -/
theorem exists_original_realization [Finite N] [Finite A] [Group.IsPerfect N]
    (pi : N →* Q) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N) (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ n, chiN.character n = chiQ.character (pi n))
    (j : A →* MulAut Q) (hj : Function.Injective j)
    (hrange : j.range = chiQ.automorphismStabilizer)
    (lift : A →* MulAut N)
    (hlift : ∀ g n, pi (lift g n) = j g (pi n))
    (i : Q →* A) (hi : ∀ q, j (i q) = MulAut.conj q)
    (S H : Subgroup A) [S.Normal] (hSi : i.range = S)
    (X : Irr A) (Y : Irr H)
    (hX : Representation.IsIrreducible (X.realization.representation.comp S.subtype))
    (hY : Representation.IsIrreducible (Y.realization.representation.comp
      (Subgroup.inclusion (inf_le_right : S ⊓ H ≤ H))))
    (hXQ : ∀ q, X (i q) = chiQ.character q)
    (hSup : S ⊔ H = ⊤) (hProper : S ⊓ H < S)
    (K : IntermediateField ℚ ℂ)
    (hField : (originalLower S H Y hY).field = K)
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiN.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U)
    (hReturn : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K sigma →
        ∃ a : A ⧸ S →* ℂˣ,
          Irr.galoisConjugate hA sigma X = X.twist (a.comp (QuotientGroup.mk' S)) ∧
          Irr.galoisConjugate hH sigma Y =
            Y.twist (a.comp ((QuotientGroup.mk' S).comp H.subtype))) :
    ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = Y.degree := by
  classical
  have hB (n : N) : MulAut.conj n ∈ chiN.automorphismStabilizer :=
    chiN.inner_le_automorphismStabilizer ⟨n, rfl⟩
  obtain ⟨e, _, hinner⟩ := exists_natural_actor_equiv pi hpi hker chiN chiQ
    hinflate j hj hrange lift hlift i hi hB
  have hS : S.map e.toMonoidHom = innerSubgroup chiN.automorphismStabilizer hB := by
    ext a
    constructor
    · intro ha
      obtain ⟨g, hg, hga⟩ := Subgroup.mem_map.mp ha
      rw [← hSi] at hg
      obtain ⟨q, rfl⟩ := hg
      obtain ⟨n, rfl⟩ := hpi q
      exact ⟨n, (hinner n).symm.trans hga⟩
    · intro ha
      obtain ⟨n, rfl⟩ := ha
      apply Subgroup.mem_map.mpr
      refine ⟨i (pi n), ?_, hinner n⟩
      rw [← hSi]
      exact ⟨pi n, rfl⟩
  have hchi (n : N) :
      X (e.symm (innerMap chiN.automorphismStabilizer hB n)) = chiN.character n := by
    rw [← hinner n, e.symm_apply_apply, hXQ]
    exact (hinflate n).symm
  have hr : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (originalLower S H Y hY).field sigma →
        ∃ a : A ⧸ S →* ℂˣ,
          Irr.galoisConjugate hA sigma X = X.twist (a.comp (QuotientGroup.mk' S)) ∧
          Irr.galoisConjugate hH sigma Y =
            Y.twist (a.comp ((QuotientGroup.mk' S).comp H.subtype)) := by
    intro sigma hsigma
    exact hReturn sigma (hField ▸ hsigma)
  obtain ⟨P, hPK, hPd⟩ := CentralInflationTransportR34.exists_original_realization
    chiN.automorphismStabilizer hB e S H hS X Y hX hY
    hA hH hBB (hBU (transportedLower chiN.automorphismStabilizer e H))
    hSup hProper hr chiN hchi
  exact ⟨P, hPK.trans hField, hPd⟩

end Feit.E6OriginalCoverActorR38
