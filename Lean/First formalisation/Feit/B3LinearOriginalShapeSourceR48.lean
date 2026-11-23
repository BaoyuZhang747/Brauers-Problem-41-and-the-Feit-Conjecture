import Feit.B3LinearOriginalFullStabilizersR47

/-! Raw source data for one of the THREE original selected shape blocks.
The structure records the actual HL and Murphy dictionaries, not sign-range
irreducibility, distinctness, a constituent list or a corrected-square result.
All these local conclusions are derived from the retained native proofs.
The original carrier used below must be the literal selected isotypic range. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalShapeSourceR48
open Representation B3LinearCrossedOperatorsR46 B3LinearOriginalProjectorR46
open B3LinearSignProjectorsR46 B3LinearDistinctCharactersR46
open HeckeBlockCorrectionR14

variable {G V A n Tab : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Ring A] [Algebra ℂ A] [Fintype n] [DecidableEq n]
  (rho : Representation ℂ G V) (shape : Fin 3) (q : ℂ)

structure RawShape where
  alpha : A ≃ₐ[ℂ] IntertwiningMap rho rho
  eta : Matrix n n ℂ →ₐ[ℂ] A
  i : n
  a : Aˣ
  b : Aˣ
  j : Aˣ
  braid : a*b*a=b*a*b
  ja : j*a=b*j
  jb : j*b=a*j
  words : ∀ M : Matrix n n ℂ, ∃ coeff : Fin 6 → ℂ,
    eta M = ∑ k, coeff k • word (a : A) (b : A) k
  D : (Matrix n n ℂ)ˣ
  longest : Units.map eta.toMonoidHom D = B3LinearCrossedOperatorsR46.longest a b
  span : ∀ x : A, ∃ M N : Matrix n n ℂ, x=eta M+eta N*(j : A)
  independent : ∀ M N : Matrix n n ℂ, eta M+eta N*(j : A)=0 → M=0 ∧ N=0
  q_nonzero : q ≠ 0
  basis : Module.Basis Tab ℂ V
  labels : Tab → Equiv.Perm (Fin 3)
  murphy : ∀ s k, actionMap rho alpha.toAlgHom
    (B3LinearA2FullTwistR46.murphy (a : A) (b : A) k) (basis s) =
    q ^ ((k.val : ℤ) + B3LinearA2FullTwistR46.content shape (labels s k)) • basis s
  J_square : (j : A)^2=q^6 • (1 : A)
  t : ℂ
  t_nonzero : t ≠ 0
  t_square : t^2=q^residualExponent shape

namespace RawShape
variable {rho shape q} (S : RawShape (A:=A) (n:=n) (Tab:=Tab) rho shape q)

def correctedUnit : Aˣ := corrected S.a S.b S.j

def normalizedOperator : A := normalized S.correctedUnit S.t S.t_nonzero

def signedOperator (b : Bool) : A := if b then S.normalizedOperator else -S.normalizedOperator

def localProjector (b : Bool) : IntertwiningMap rho rho :=
  S.alpha (originalProjector S.eta S.i (S.signedOperator b))

theorem corrected_square : (S.correctedUnit : A)^2=q^residualExponent shape • (1 : A) := by
  have hinj : Function.Injective (actionMap rho S.alpha.toAlgHom) := by
    intro x y h
    apply S.alpha.injective
    ext v
    exact LinearMap.congr_fun h v
  exact original_corrected_square shape q S.q_nonzero S.a S.b S.j S.braid S.ja S.jb
    (actionMap rho S.alpha.toAlgHom) hinj S.basis S.labels S.murphy S.J_square

theorem normalized_square : S.normalizedOperator*S.normalizedOperator=1 := by
  apply normalized_square_from S.correctedUnit S.t S.t_nonzero
  rw [S.t_square]
  exact S.corrected_square

theorem normalized_commutes (M : Matrix n n ℂ) : Commute (S.eta M) S.normalizedOperator :=
  B3LinearOriginalProjectorR46.normalized_commutes S.eta S.correctedUnit S.t S.t_nonzero
    (corrected_commutes_matrix S.eta S.a S.b S.j S.braid S.ja S.jb S.words) M

theorem normalized_span (x : A) :
    ∃ M N : Matrix n n ℂ, x=S.eta M+S.eta N*S.normalizedOperator :=
  B3LinearOriginalProjectorR46.normalized_span S.eta S.correctedUnit S.t S.t_nonzero
    (B3LinearOriginalHLBridgeR46.corrected_span S.eta S.a S.b S.j S.D S.longest S.span) x

theorem normalized_independent (M N : Matrix n n ℂ)
    (h : S.eta M+S.eta N*S.normalizedOperator=0) : M=0 ∧ N=0 :=
  B3LinearOriginalProjectorR46.normalized_independent S.eta S.correctedUnit S.t S.t_nonzero
    (B3LinearOriginalHLBridgeR46.corrected_independent S.eta S.a S.b S.j S.D S.longest
      S.independent) M N h

theorem signed_primitive (b : Bool) :
    PrimitiveIdempotentR2.IsPrimitive (originalProjector S.eta S.i (S.signedOperator b)) := by
  cases b
  · exact originalProjector_primitive S.eta S.i (-S.normalizedOperator)
      (by simpa using S.normalized_square) (fun M => (S.normalized_commutes M).neg_right)
      (negative_span S.eta S.normalizedOperator S.normalized_span)
      (negative_independent S.eta S.normalizedOperator S.normalized_independent)
  · exact originalProjector_primitive S.eta S.i S.normalizedOperator S.normalized_square
      S.normalized_commutes S.normalized_span S.normalized_independent

theorem local_idempotent (b : Bool) : IsIdempotentElem (S.localProjector b) :=
  (S.signed_primitive b).1.map S.alpha

theorem local_irreducible (b : Bool) : IsIrreducible (S.localProjector b).range.toRepresentation := by
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact SimplePrimitiveRangeEquivalenceR18.range_irreducible_of_ringEquiv
    rho S.alpha.toRingEquiv _ (S.signed_primitive b)

theorem local_characters_distinct :
    (S.localProjector false).range.toRepresentation.character ≠
      (S.localProjector true).range.toRepresentation.character :=
  original_sign_characters_distinct rho S.alpha S.eta S.i S.normalizedOperator
    S.normalized_square S.normalized_commutes S.normalized_span S.normalized_independent

end RawShape
end Feit.B3LinearOriginalShapeSourceR48
