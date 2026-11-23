import Feit.B3LinearOriginalCharacterActionsR47
import Feit.B3LinearOriginalFieldRangesR46
import Feit.B3LinearOriginalHLBridgeR46
import Feit.OrdinaryCoordinates

/-! The actual two characters in one original B3 linear A2 block and
their full stabilizers. The raw same-block HL dictionary, individual
Murphy eigenvalues, field permutation and diagonal normalizer produce
the literal two irreducible trace functions. No irreducibility, character
distinctness, field fixation or character-stabilizer output is an input.
The original three-block Jordan identification and lower matching remain
separate; the original rational operator dictionary is still a precise
published-source application obligation. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalFullStabilizersR47
open Representation B3LinearOriginalProjectorR46 B3LinearSignProjectorsR46
open CyclicAutomorphismAmbient
open B3LinearCrossedOperatorsR46 B3LinearOriginalFieldRangesR46
open B3LinearOriginalCharacterActionsR47 B3LinearDistinctCharactersR46
open HeckeBlockCorrectionR14

variable {A G V n Tab : Type*} [Ring A] [Algebra ℂ A] [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Fintype n] [DecidableEq n]
  (rho : Representation ℂ G V) (alpha : A ≃ₐ[ℂ] IntertwiningMap rho rho)
  (eta : Matrix n n ℂ →ₐ[ℂ] A) (i : n)
  (a b j : Aˣ) (hbraid : a*b*a=b*a*b) (hja : j*a=b*j) (hjb : j*b=a*j)
  (hwords : ∀ M : Matrix n n ℂ, ∃ coeff : Fin 6 → ℂ,
    eta M = ∑ k, coeff k • word (a : A) (b : A) k)
  (Dmat : (Matrix n n ℂ)ˣ) (hDmat : Units.map eta.toMonoidHom Dmat = longest a b)
  (hrawspan : ∀ x : A, ∃ M N : Matrix n n ℂ, x=eta M+eta N*(j : A))
  (hrawind : ∀ M N : Matrix n n ℂ, eta M+eta N*(j : A)=0 → M=0 ∧ N=0)
  (shape : Fin 3) (q : ℂ) (hq : q ≠ 0)
  (basis : Module.Basis Tab ℂ V) (labels : Tab → Equiv.Perm (Fin 3))
  (hMurphy : ∀ s k, actionMap rho alpha.toAlgHom
    (B3LinearA2FullTwistR46.murphy (a : A) (b : A) k) (basis s) =
    q ^ ((k.val : ℤ) + B3LinearA2FullTwistR46.content shape (labels s k)) • basis s)
  (hJ : (j : A)^2 = q^6 • (1 : A))
  (t : ℂ) (ht : t ≠ 0) (htq : t^2=q^residualExponent shape)
  (Phi : (Module.End ℂ V)ˣ) (phi : MulAut G)
  (hPhiA : Commute Phi (actingUnit rho alpha.toAlgHom a))
  (hPhiB : Commute Phi (actingUnit rho alpha.toAlgHom b))
  (hPhiJ : Commute Phi (actingUnit rho alpha.toAlgHom j))
  (hPhiCov : ∀ g, Phi.val*rho g*Phi.inv=rho (phi g))
  (delta : A ≃ₐ[ℂ] A) (deltaG : MulAut G) (D : (Module.End ℂ V)ˣ)
  (hDeltaCov : ∀ g, D.val*rho g*D.inv=rho (deltaG g))
  (hDeltaConj : ∀ x : A,
    D.val*(alpha x).toLinearMap*D.inv=(alpha (delta x)).toLinearMap)
  (ha : delta (a : A)=(a : A)) (hb : delta (b : A)=(b : A))
  (hj : delta (j : A)=-(j : A))
  (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi deltaG)

include hbraid hja hjb hwords hDmat hrawspan hrawind hq hMurphy hJ htq
  hPhiA hPhiB hPhiJ hPhiCov hDeltaCov hDeltaConj ha hb hj hform in
theorem original_pair_full_stabilizers :
    ∃ chip chim : Irr G,
      (chip : G → ℂ) = (alpha (originalProjector eta i
        (normalized (corrected a b j) t ht))).range.toRepresentation.character ∧
      (chim : G → ℂ) = (alpha (originalProjector eta i
        (-normalized (corrected a b j) t ht))).range.toRepresentation.character ∧
      chim ≠ chip ∧
      (∀ g, chip (phi g)=chip g) ∧ (∀ g, chim (phi g)=chim g) ∧
      (∀ g, chim (deltaG g)=chip g) ∧
      characterStabilizer chip = (CyclicLiftSourceTransportR14.action phi).range ∧
      characterStabilizer chim = (CyclicLiftSourceTransportR14.action phi).range := by
  classical
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hspan := B3LinearOriginalHLBridgeR46.corrected_span eta a b j Dmat hDmat hrawspan
  have hind := B3LinearOriginalHLBridgeR46.corrected_independent eta a b j Dmat hDmat hrawind
  have hinj : Function.Injective (actionMap rho alpha.toAlgHom) := by
    intro x y h
    apply alpha.injective
    ext v
    exact LinearMap.congr_fun h v
  have hC : ((corrected a b j : Aˣ) : A)^2=t^2 • (1 : A) := by
    rw [htq]
    exact original_corrected_square shape q hq a b j hbraid hja hjb
      (actionMap rho alpha.toAlgHom) hinj basis labels hMurphy hJ
  let c := normalized (corrected a b j) t ht
  have hc : c*c=1 := normalized_square_from (corrected a b j) t ht hC
  have hcomm := normalized_commutes eta (corrected a b j) t ht
    (corrected_commutes_matrix eta a b j hbraid hja hjb hwords)
  have hspanC := normalized_span eta (corrected a b j) t ht hspan
  have hindC := normalized_independent eta (corrected a b j) t ht hind
  have hp := originalProjector_primitive eta i c hc hcomm hspanC hindC
  have hm := originalProjector_primitive eta i (-c) (by simpa using hc)
    (fun M => (hcomm M).neg_right) (negative_span eta c hspanC)
    (negative_independent eta c hindC)
  have hirp := SimplePrimitiveRangeEquivalenceR18.range_irreducible_of_ringEquiv
    rho alpha.toRingEquiv (originalProjector eta i c) hp
  have hirm := SimplePrimitiveRangeEquivalenceR18.range_irreducible_of_ringEquiv
    rho alpha.toRingEquiv (originalProjector eta i (-c)) hm
  let chip : Irr G := ⟨(alpha (originalProjector eta i c)).range.toRepresentation.character,
    ⟨OrdinaryIrreducibleCharacter.ofRepresentation _ hirp,
      OrdinaryIrreducibleCharacter.ofRepresentation_character _ hirp⟩⟩
  let chim : Irr G := ⟨(alpha (originalProjector eta i (-c))).range.toRepresentation.character,
    ⟨OrdinaryIrreducibleCharacter.ofRepresentation _ hirm,
      OrdinaryIrreducibleCharacter.ofRepresentation_character _ hirm⟩⟩
  have hne : chim ≠ chip := by
    intro heq
    exact original_sign_characters_distinct rho alpha eta i c hc hcomm hspanC hindC
      (congrArg (fun chi : Irr G => (chi : G → ℂ)) heq)
  have hfixp : ∀ g, chip (phi g)=chip g :=
    literal_range_field_fixed rho _ Phi phi
      (original_commutant_fixed rho alpha Phi a b j hPhiA hPhiB hPhiJ
        eta hwords hspan _) hPhiCov
  have hfixm : ∀ g, chim (phi g)=chim g :=
    literal_range_field_fixed rho _ Phi phi
      (original_commutant_fixed rho alpha Phi a b j hPhiA hPhiB hPhiJ
        eta hwords hspan _) hPhiCov
  have hswap : ∀ g, chim (deltaG g)=chip g :=
    original_diagonal_character_exchange rho alpha delta deltaG D hDeltaCov hDeltaConj
      a b j ha hb hj eta hwords i t ht
  have hnotp : ¬ ∀ g, chip (deltaG g)=chip g :=
    original_positive_character_not_diagonal_fixed rho alpha delta deltaG D
      hDeltaCov hDeltaConj a b j ha hb hj eta hwords i t ht hc hcomm hspanC hindC
  have hnotm : ¬ ∀ g, chim (deltaG g)=chim g :=
    original_negative_character_not_diagonal_fixed rho alpha delta deltaG D
      hDeltaCov hDeltaConj a b j ha hb hj eta hwords i t ht hc hcomm hspanC hindC
  exact ⟨chip,chim,rfl,rfl,hne,hfixp,hfixm,hswap,
    B3PairedStabilizerR44.stabilizer_eq_action_range phi deltaG chip hform hfixp hnotp,
    B3PairedStabilizerR44.stabilizer_eq_action_range phi deltaG chim hform hfixm hnotm⟩

end Feit.B3LinearOriginalFullStabilizersR47
