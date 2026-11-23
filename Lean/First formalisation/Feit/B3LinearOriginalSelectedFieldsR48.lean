import Feit.B3LinearOriginalSelectedResponseR48
import Feit.B3LinearOriginalCoefficientOperatorsR48
import Feit.B3LinearOriginalCoefficientFieldsR48

/-! Exact quadratic field on the selected ORIGINAL A2-isotypic range.
The rational central shape projector is expressed in the original whole
T1,T2 words, so coefficient fixedness is derived before restricting the
actual induced-space response. The one-factor full commutant dictionary
is imposed only on this literal selected range. Its T1,T2,J are the actual
restrictions of the same whole-induced rational averages. No projector,
operator or character response outcome is a main source premise.
The same K-model comparison and Jordan label identification stay explicit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Feit.B3LinearOriginalSelectedFieldsR48
open Representation B3LinearOriginalProjectorR46 B3LinearCrossedOperatorsR46
open B3LinearOriginalInducedResponseR48 B3LinearOriginalSelectedResponseR48
open B3LinearOriginalCoefficientOperatorsR48 B3LinearSignProjectorsR46
open StandardMatrixProductCornerR2 RadicalAverageTranslationR14
open HeckeBlockCorrectionR14 (actionMap)

variable {G A n : Type*} [Group G] [Fintype G] [Ring A] [Algebra ℂ A]
  [Fintype n] [DecidableEq n]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ) = (c : ℂ))

local instance wholeSpaceAddCommGroup : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))

local instance wholeCommutantRing : Ring (IntertwiningMap (original B beta) (original B beta)) :=
  fast_instance% { (inferInstance : Semiring (IntertwiningMap (original B beta) (original B beta))),
    (inferInstance : AddCommGroup (IntertwiningMap (original B beta) (original B beta))) with
    intCast := fun z => z • (1 : IntertwiningMap (original B beta) (original B beta)),
    intCast_ofNat := natCast_zsmul _,
    intCast_negSucc := negSucc_zsmul _ }

variable (T1 T2 J : (IntertwiningMap (original B beta) (original B beta))ˣ)
  (U : Fin 3 → Subgroup G) (rep : Fin 3 → G) (scale : Fin 3 → ℚ)
  (hT1 : ∀ f : Space B beta, (T1.val f).val =
    (scale 0 : ℂ) • theta (K := ℂ) (U 0) (rep 0) f.val)
  (hT2 : ∀ f : Space B beta, (T2.val f).val =
    (scale 1 : ℂ) • theta (K := ℂ) (U 1) (rep 1) f.val)
  (hJ : ∀ f : Space B beta, (J.val f).val =
    (scale 2 : ℂ) • theta (K := ℂ) (U 2) (rep 2) f.val)
  (p : IntertwiningMap (original B beta) (original B beta))

local instance selectedAddCommGroup : AddCommGroup ↥p.range.toSubmodule :=
  Submodule.addCommGroup p.range.toSubmodule

variable (hpwords : ∃ coeff : Fin 6 → ℚ, p =
    ∑ k, (coeff k : ℂ) • word T1.val T2.val k)
  (alpha : A ≃ₐ[ℂ] IntertwiningMap p.range.toRepresentation p.range.toRepresentation)
  (eta : Matrix n n ℂ →ₐ[ℂ] A) (i : n) (a b j : Aˣ)
  (ha : ∀ x : ↥p.range.toSubmodule, (alpha a.val x : Space B beta) = T1.val (x : Space B beta))
  (hb : ∀ x : ↥p.range.toSubmodule, (alpha b.val x : Space B beta) = T2.val (x : Space B beta))
  (hj : ∀ x : ↥p.range.toSubmodule, (alpha j.val x : Space B beta) = J.val (x : Space B beta))
  (he : ∃ coeff : Fin 6 → ℚ, eta (diagonalUnit i) =
    ∑ k, (coeff k : ℂ) • word (a : A) (b : A) k)
  (t : ℂ) (ht : t ≠ 0)
  (hC : ((corrected a b j : Aˣ) : A)^2=t^2 • (1 : A))
  (hcomm : ∀ M, Commute (eta M) ((corrected a b j : Aˣ) : A))
  (hspan : ∀ x : A, ∃ M N : Matrix n n ℂ,
    x=eta M+eta N*((corrected a b j : Aˣ) : A))
  (hind : ∀ M N : Matrix n n ℂ,
    eta M+eta N*((corrected a b j : Aˣ) : A)=0 → M=0 ∧ N=0)
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hdegree : Module.finrank ℚ K ≤ 2)
  {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (model : Representation K G W)

local instance signAddCommGroup :
    AddCommGroup ↥(alpha (originalProjector eta i (normalized (corrected a b j) t ht))).range.toSubmodule :=
  Submodule.addCommGroup _

variable (hmodel : ∀ g : G, Representation.character (k := ℂ) (G := G)
    (V := ↥(alpha (originalProjector eta i (normalized (corrected a b j) t ht))).range.toSubmodule)
    (alpha (originalProjector eta i (normalized (corrected a b j) t ht))).range.toRepresentation g =
    (IntegralReduction.baseChange (O := K) (k := ℂ) model).character g)
  (sigma : ℂ ≃ₐ[ℚ] ℂ) (htsigma : sigma t = -t)

local instance : RingHomInvPair sigma.toRingEquiv.toRingHom sigma.symm.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma.toRingEquiv
local instance : RingHomInvPair sigma.symm.toRingEquiv.toRingHom sigma.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma.toRingEquiv

include hbeta hT1 hT2 hJ hpwords ha hb hj he hC hcomm hspan hind hdegree hmodel htsigma in
theorem original_selected_quadratic_field :
    characterField (Representation.character (k := ℂ) (G := G)
      (V := ↥(alpha (originalProjector eta i (normalized (corrected a b j) t ht))).range.toSubmodule)
      (alpha (originalProjector eta i (normalized (corrected a b j) t ht))).range.toRepresentation) = K := by
  let S0 := response B beta hbeta sigma
  have hA0 : ∀ x, S0 (T1.val x)=T1.val (S0 x) :=
    rational_average_fixed B beta hbeta sigma T1.val (U 0) (rep 0) (scale 0) hT1
  have hB0 : ∀ x, S0 (T2.val x)=T2.val (S0 x) :=
    rational_average_fixed B beta hbeta sigma T2.val (U 1) (rep 1) (scale 1) hT2
  have hJ0 : ∀ x, S0 (J.val x)=J.val (S0 x) :=
    rational_average_fixed B beta hbeta sigma J.val (U 2) (rep 2) (scale 2) hJ
  have hp : ∀ x, S0 (p x)=p (S0 x) :=
    original_rational_matrix_unit_fixed (original B beta) (AlgHom.id ℂ _)
      sigma S0.toLinearMap T1 T2 hA0 hB0 p hpwords
  let S := selectedResponse B beta hbeta p sigma hp
  have hA : ∀ x, S (alpha a.val x)=alpha a.val (S x) :=
    selected_operator_fixed B beta hbeta p sigma hp (alpha a.val) T1.val ha hA0
  have hB : ∀ x, S (alpha b.val x)=alpha b.val (S x) :=
    selected_operator_fixed B beta hbeta p sigma hp (alpha b.val) T2.val hb hB0
  have hJJ : ∀ x, S (alpha j.val x)=alpha j.val (S x) :=
    selected_operator_fixed B beta hbeta p sigma hp (alpha j.val) J.val hj hJ0
  have hE := original_rational_matrix_unit_fixed p.range.toRepresentation alpha.toAlgHom
    sigma S.toLinearMap a b hA hB (eta (diagonalUnit i)) he
  have hCorrected := original_corrected_fixed p.range.toRepresentation alpha.toAlgHom
    sigma S.toLinearMap a b j hA hB hJJ
  exact B3LinearOriginalCoefficientFieldsR48.original_quadratic_field_exact
    p.range.toRepresentation alpha eta i (corrected a b j) t ht hC hcomm hspan hind
    K model hmodel hdegree sigma S hE hCorrected htsigma
    (selected_right B beta hbeta p sigma hp)

end Feit.B3LinearOriginalSelectedFieldsR48
