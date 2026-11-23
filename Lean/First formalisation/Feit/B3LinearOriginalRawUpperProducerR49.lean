import Feit.B3LinearOriginalSelectedShapeR49
import Feit.B3LinearOriginalTwelveWordBasisR49
import Feit.B3LinearOriginalUpperSourceR48
import Feit.B3LinearOriginalSelectedAverageSignR49
import Feit.B3LinearOriginalSelectedFieldR49
import Feit.B3LinearOriginalUpperFieldSpliceR49
import Feit.B3LinearOriginalRawShapeSignR49

/-! WORK: original RawUpperSource constructor on the literal coefficient
shape range. The whole coefficient-field HL basis is constructed from the
original complex basis and the same three averages. No selected commutant
span or scalar-extension comparison is an independent source outcome. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.B3LinearOriginalRawUpperProducerR49
open Representation StandardMatrixProductCornerR2 B3LinearOriginalBlockSelectionR49
open B3LinearOriginalSelectedShapeR49 B3LinearOriginalBlockRelationsR49
open B3LinearOriginalProjectorR46 B3LinearCrossedOperatorsR46
open B3LinearOriginalInducedResponseR48 B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalTwelveWordBasisR49 B3LinearOriginalCrossedBasisR49
open B3LinearOriginalUpperSourceR48 HeckeBlockCorrectionR14
open RadicalAverageTranslationR14 (theta)

private theorem word_map {k A0 A1 : Type*} [CommSemiring k] [Ring A0] [Ring A1]
    [Algebra k A0] [Algebra k A1] (f : A0 →ₐ[k] A1) (x y : A0) (k : Fin 6) :
    f (word x y k)=word (f x) (f y) k := by
  fin_cases k <;> simp [word,map_mul]

section AverageTuple
variable {k G V J : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [Fintype J] [DecidableEq J] (n : J → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (rho : Representation k G V)
  (eta : MatrixProduct (K:=k) n →ₐ[k] IntertwiningMap rho rho)
  (aH bH : (MatrixProduct (K:=k) n)ˣ) (j : (IntertwiningMap rho rho)ˣ)
def wholeAverages : Fin 3 → IntertwiningMap rho rho :=
  ![(wholeUnit n rho eta aH).val,(wholeUnit n rho eta bH).val,j.val]
end AverageTuple

variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  (B : Subgroup G) (beta : B→*ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ)=(c : ℂ))
  (K : IntermediateField ℚ ℂ)
local instance subgroupFintype : Fintype B := Fintype.ofFinite B
local instance fieldAdd : AddCommGroup (fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance fieldModule : Module K (fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance originalAdd : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local notation "RK" => fieldInduction B beta hbeta K
local notation "RC" => original B beta
local instance wholeRing : Ring (IntertwiningMap RK RK) := fast_instance%
  { (inferInstance : Semiring (IntertwiningMap RK RK)),
    (inferInstance : AddCommGroup (IntertwiningMap RK RK)) with
    intCast := fun z => z • (1 : IntertwiningMap RK RK)
    intCast_ofNat := natCast_zsmul _
    intCast_negSucc := negSucc_zsmul _ }

variable (n : I→Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eta : MatrixProduct (K:=K) n →ₐ[K]
    IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
  (i : I) (aH bH : (MatrixProduct (K:=K) n)ˣ)
  (j : (IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))ˣ)
local notation "TK" => wholeAverages n RK eta aH bH j
local notation "a" => wholeUnit n RK eta aH
local notation "b" => wholeUnit n RK eta bH
local notation "pK" => shapeProjector n RK eta i

variable
  (TC : Fin 3→IntertwiningMap (original B beta) (original B beta))
  (U : Fin 3→Subgroup G) (rep : Fin 3→G) (scale : Fin 3→K)
  (hTK : ∀ k (v : fieldSpace B beta hbeta K),
    (wholeAverages n (fieldInduction B beta hbeta K) eta aH bH j k v).val=
      scale k • theta (K:=K) (U k) (rep k) v.val)
  (hTC : ∀ k (v : Space B beta),
    (TC k v).val=algebraMap K ℂ (scale k) • theta (K:=ℂ) (U k) (rep k) v.val)
  (basisC : Module.Basis (Fin 6×Bool) ℂ (IntertwiningMap (original B beta) (original B beta)))
  (hHL : ∀ l, basisC l=twelveWords (original B beta) TC l)
  (basisH : Module.Basis (Fin 6) K (MatrixProduct (K:=K) n))
  (hH : ∀ k, eta (basisH k)=word
    (wholeUnit n (fieldInduction B beta hbeta K) eta aH :
      IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
    (wholeUnit n (fieldInduction B beta hbeta K) eta bH :
      IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)) k)

private def coefficientBasis : Module.Basis (Fin 6×Bool) K (IntertwiningMap RK RK) :=
  originalBasis B beta hbeta K TK TC U rep scale hTK hTC basisC hHL

include hTK hTC hHL hH in
private theorem coefficientBasis_words (l : Fin 6×Bool) :
    coefficientBasis B beta hbeta K n eta aH bH j TC U rep scale hTK hTC basisC hHL l=
      eta (basisH l.1)*(if l.2 then (j : IntertwiningMap RK RK) else 1) := by
  rw [coefficientBasis,originalBasis_apply,hH]
  rfl

local notation "Rp" => Subrepresentation.toRepresentation (IntertwiningMap.range RK RK (shapeProjector n RK eta i))
local instance selectedAdd : AddCommGroup ↥(shapeProjector n RK eta i).range.toSubmodule :=
  Submodule.addCommGroup (shapeProjector n RK eta i).range.toSubmodule
local instance selectedModule : Module K ↥(shapeProjector n RK eta i).range.toSubmodule :=
  Submodule.module (shapeProjector n RK eta i).range.toSubmodule
local instance selectedRing : Ring (IntertwiningMap Rp Rp) := fast_instance%
  { (inferInstance : Semiring (IntertwiningMap Rp Rp)),
    (inferInstance : AddCommGroup (IntertwiningMap Rp Rp)) with
    intCast := fun z => z • (1 : IntertwiningMap Rp Rp)
    intCast_ofNat := natCast_zsmul _
    intCast_negSucc := negSucc_zsmul _ }
local instance fieldEndModule : Module K (Module.End K (fieldSpace B beta hbeta K)) :=
  LinearMap.module (S:=K) (R:=K) (R₂:=K)
    (M:=fieldSpace B beta hbeta K) (M₂:=fieldSpace B beta hbeta K) (σ₁₂:=RingHom.id K)
local instance fieldEndSMul : SMul K (Module.End K (fieldSpace B beta hbeta K)) :=
  (fieldEndModule B beta hbeta K).toSMul
private def endModule {k V : Type*} [Field k] [AddCommGroup V] [Module k V] :
    Module k (Module.End k V) :=
  LinearMap.module (S:=k) (R:=k) (R₂:=k) (M:=V) (M₂:=V) (σ₁₂:=RingHom.id k)
local instance selectedEndModule : Module K (Module.End K ↥(shapeProjector n RK eta i).range.toSubmodule) :=
  @endModule K ↥(shapeProjector n RK eta i).range.toSubmodule (inferInstance : Field K)
    (selectedAdd B beta hbeta K n eta i) (selectedModule B beta hbeta K n eta i)
local instance selectedEndSMul : SMul K (Module.End K ↥(shapeProjector n RK eta i).range.toSubmodule) :=
  (selectedEndModule B beta hbeta K n eta i).toSMul

variable
  (hbraid : wholeUnit n (fieldInduction B beta hbeta K) eta aH *
    wholeUnit n (fieldInduction B beta hbeta K) eta bH * wholeUnit n (fieldInduction B beta hbeta K) eta aH =
    wholeUnit n (fieldInduction B beta hbeta K) eta bH *
    wholeUnit n (fieldInduction B beta hbeta K) eta aH * wholeUnit n (fieldInduction B beta hbeta K) eta bH)
  (hja : j*wholeUnit n (fieldInduction B beta hbeta K) eta aH=
    wholeUnit n (fieldInduction B beta hbeta K) eta bH*j)
  (hjb : j*wholeUnit n (fieldInduction B beta hbeta K) eta bH=
    wholeUnit n (fieldInduction B beta hbeta K) eta aH*j)

local notation "ha0" => matrix_commutes n RK eta i aH
local notation "hb0" => matrix_commutes n RK eta i bH
local notation "hj0" => original_shape_stable n RK eta i aH bH j basisH hH hbraid hja hjb
local notation "sa" => selectedJ n RK eta i a ha0
local notation "sb" => selectedJ n RK eta i b hb0
local notation "sj" => selectedJ n RK eta i j hj0
local notation "eta0" => selectedEta n RK eta i
local notation "alpha0" => (_root_.AlgEquiv.refl : (IntertwiningMap Rp Rp) ≃ₐ[K] (IntertwiningMap Rp Rp))
local notation "bA" => coefficientBasis B beta hbeta K n eta aH bH j TC U rep scale hTK hTC basisC hHL
local notation "hA" => coefficientBasis_words B beta hbeta K n eta aH bH j TC U rep scale hTK hTC basisC hHL basisH hH

include hTK hTC hHL hH hbraid hja hjb in
private theorem selected_corrected_span (x : IntertwiningMap Rp Rp) :
    ∃ M N : Matrix (n i) (n i) K,
      x=eta0 M+eta0 N*(corrected sa sb sj).val := by
  let D := factorUnit n i aH*factorUnit n i bH*factorUnit n i aH
  have hD : Units.map (eta0).toMonoidHom D=longest sa sb := by
    change Units.map (eta0).toMonoidHom _=sa*sb*sa
    simp only [D,selected_matrix_unit,map_mul]
  exact B3LinearOriginalHLBridgeR46.corrected_span eta0 sa sb sj D hD
    (selected_span n RK eta i j hj0 (B3LinearOriginalCrossedBasisR49.whole_span eta j.val basisH bA hA)) x

include hTK hTC hHL hH hbraid hja hjb in
private theorem selected_corrected_independent (M N : Matrix (n i) (n i) K)
    (hz : eta0 M+eta0 N*(corrected sa sb sj).val=0) : M=0 ∧ N=0 := by
  let D := factorUnit n i aH*factorUnit n i bH*factorUnit n i aH
  have hD : Units.map (eta0).toMonoidHom D=longest sa sb := by
    change Units.map (eta0).toMonoidHom _=sa*sb*sa
    simp only [D,selected_matrix_unit,map_mul]
  exact B3LinearOriginalHLBridgeR46.corrected_independent eta0 sa sb sj D hD
    (selected_independent n RK eta i j hj0
      (B3LinearOriginalCrossedBasisR49.whole_independent eta j.val basisH bA hA)) M N hz

include hH in
private theorem shape_polynomial (coeffQ : Fin 6→ℚ)
    (hcoeff : ∀ k, basisH.repr (Pi.single i (1 : Matrix (n i) (n i) K)) k=algebraMap ℚ K (coeffQ k)) :
    (pK).toLinearMap=∑ k, @SMul.smul K (Module.End K (fieldSpace B beta hbeta K))
      (fieldEndModule B beta hbeta K).toSMul (algebraMap ℚ K (coeffQ k))
      (word (TK 0).toLinearMap (TK 1).toLinearMap k) := by
  have h := whole_matrix_words n RK eta aH bH basisH hH
    (Pi.single i (1 : Matrix (n i) (n i) K))
  simp only [hcoeff] at h
  have he := congrArg (actionMap RK (AlgHom.id K (IntertwiningMap RK RK))) h
  simp only [map_sum,map_smul,word_map] at he
  calc
    (pK).toLinearMap = actionMap RK (AlgHom.id K (IntertwiningMap RK RK))
        (eta (Pi.single i (1 : Matrix (n i) (n i) K))) := rfl
    _ = _ := he
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rfl

include hH in
private theorem matrix_polynomial (idx : n i) (coeffQ : Fin 6→ℚ)
    (hcoeff : ∀ k, basisH.repr (Pi.single i (diagonalUnit (K:=K) idx)) k=algebraMap ℚ K (coeffQ k)) :
    actionMap Rp (alpha0).toAlgHom (eta0 (diagonalUnit idx)) =
      ∑ k, @SMul.smul K (Module.End K ↥(pK).range.toSubmodule)
        (selectedEndModule B beta hbeta K n eta i).toSMul (algebraMap ℚ K (coeffQ k))
        (word (actingUnit Rp (alpha0).toAlgHom sa).val
          (actingUnit Rp (alpha0).toAlgHom sb).val k) := by
  have h := selected_matrix_words n RK eta i a b ha0 hb0 (diagonalUnit idx) _
    (whole_matrix_words n RK eta aH bH basisH hH (Pi.single i (diagonalUnit (K:=K) idx)))
  simp only [hcoeff] at h
  have he := congrArg (actionMap Rp (alpha0).toAlgHom) h
  simp only [map_sum,map_smul,word_map] at he
  exact he.trans (Finset.sum_congr rfl (fun k hk => by rfl))

variable (phi : MulAut G)
  (hB : B.map phi.toMonoidHom=B)
  (hline : ∀ b0 : B, beta (CoinducedAutomorphismTransportR13.subgroupEquiv phi B B hB b0)=beta b0)
  (hU : ∀ k, (U k).map phi.toMonoidHom=U k)
  (hrep : ∀ k, phi (rep k)=rep k)
  (shapeCoeffQ : Fin 6→ℚ)
  (hshapeRow : ∀ k, basisH.repr (Pi.single i (1 : Matrix (n i) (n i) K)) k=
    algebraMap ℚ K (shapeCoeffQ k))

local notation "hpolyK" => shape_polynomial B beta hbeta K n eta i aH bH j basisH hH shapeCoeffQ hshapeRow
local notation "TK2" => (fun k : Fin 2 => TK (Fin.castSucc k))
local notation "U2" => (fun k : Fin 2 => U (Fin.castSucc k))
local notation "rep2" => (fun k : Fin 2 => rep (Fin.castSucc k))
local notation "scale2" => (fun k : Fin 2 => scale (Fin.castSucc k))
local notation "hTK2" => (fun k : Fin 2 => hTK (Fin.castSucc k))
local notation "hU2" => (fun k : Fin 2 => hU (Fin.castSucc k))
local notation "hrep2" => (fun k : Fin 2 => hrep (Fin.castSucc k))

private def selectedFieldFromAverages : (Module.End K ↥(pK).range.toSubmodule)ˣ :=
  B3LinearOriginalSelectedFieldR49.selectedField B beta hbeta K phi hB hline
    TK2 U2 rep2 scale2 hTK2 hU2 hrep2 pK
    (fun k => algebraMap ℚ K (shapeCoeffQ k)) hpolyK

local notation "Phi" => selectedFieldFromAverages B beta hbeta K n eta i aH bH j U rep scale hTK basisH hH
  phi hB hline hU hrep shapeCoeffQ hshapeRow

private theorem field_commutes (k : Fin 3) (A : (IntertwiningMap Rp Rp)ˣ)
    (hA0 : ∀ x : ↥(pK).range.toSubmodule, ((A : IntertwiningMap Rp Rp) x : fieldSpace B beta hbeta K)=TK k x) :
    Commute Phi (actingUnit Rp (alpha0).toAlgHom A) :=
  B3LinearOriginalUpperFieldSpliceR49.identity_acting_average_commutes
    B beta hbeta K phi hB hline TK2 U2 rep2 scale2 hTK2 hU2 hrep2 pK
    (fun k => algebraMap ℚ K (shapeCoeffQ k)) hpolyK
    A (TK k) (U k) (rep k) (scale k) (hTK k) (hU k) (hrep k) hA0

variable (pC : IntertwiningMap (original B beta) (original B beta))
  (hpC : IsIdempotentElem pC)
local instance complexSelectedAdd : AddCommGroup ↥pC.range.toSubmodule :=
  Submodule.addCommGroup pC.range.toSubmodule
local instance complexSelectedModule : Module ℂ ↥pC.range.toSubmodule :=
  Submodule.module pC.range.toSubmodule
variable {AC0 nC TabC TabK : Type*} [Ring AC0] [Algebra ℂ AC0]
  [Fintype nC] [DecidableEq nC]
  (shape : Fin 3) (qC : ℂ)
  (S : B3LinearOriginalShapeSourceR48.RawShape (A:=AC0) (n:=nC) (Tab:=TabC)
    pC.range.toRepresentation shape qC)

local notation "ACu" => (fun k : Fin 3 =>
  actingUnit pC.range.toRepresentation S.alpha.toAlgHom (![S.a,S.b,S.j] k))

/-- The original source producer. The only HL basis input is the published
complex twelve-word basis. Its coefficient-field basis, selected crossed
commutant, prime-field unit and both comparisons are all constructed here.
The complex target is the same RawShape sign, not a freely chosen projector. -/
def originalSource
    (hpolyC : pC.toLinearMap=∑ k, algebraMap K ℂ (algebraMap ℚ K (shapeCoeffQ k)) •
      word (TC 0).toLinearMap (TC 1).toLinearMap k)
    (idx : n i) (q : K) (hq : q ≠ 0)
    (basis : Module.Basis TabK K ↥(pK).range.toSubmodule)
    (labels : TabK→Equiv.Perm (Fin 3))
    (hMurphy : ∀ s k, actionMap Rp (alpha0).toAlgHom
      (B3LinearA2FullTwistR46.murphy (sa : IntertwiningMap Rp Rp) (sb : IntertwiningMap Rp Rp) k)
      (basis s)=@SMul.smul K ↥(pK).range.toSubmodule (selectedModule B beta hbeta K n eta i).toSMul
        (q^((k.val : ℤ)+B3LinearA2FullTwistR46.content shape (labels s k))) (basis s))
    (hJ2 : (j : IntertwiningMap RK RK)^2=q^6 • 1)
    (matrixCoeffQ : Fin 6→ℚ)
    (hMatrixRow : ∀ k, basisH.repr (Pi.single i (diagonalUnit (K:=K) idx)) k=
      algebraMap ℚ K (matrixCoeffQ k))
    (hLC : ∀ k (x : ↥pC.range.toSubmodule),
      (S.alpha ((![S.a,S.b,S.j] k).val) x : Space B beta)=TC k x)
    (hMatrixC : actionMap pC.range.toRepresentation S.alpha.toAlgHom
      (S.eta (diagonalUnit S.i))=∑ k, algebraMap K ℂ (algebraMap ℚ K (matrixCoeffQ k)) •
        word (ACu 0).val (ACu 1).val k)
    (sign : Bool) (t : K) (ht : t ≠ 0) (ht2 : t^2=q^residualExponent shape)
    (htC : algebraMap K ℂ t=if sign then S.t else -S.t) :
    RawUpperSource (A:=IntertwiningMap Rp Rp) (n:=n i) (Tab:=TabK)
      B beta hbeta K pC hpC (S.localProjector sign) phi where
  «pK» := pK
  hpK := shape_idempotent n RK eta i
  hshape := B3LinearOriginalAverageWordsR49.original_shape_conjugation
    B beta hbeta K TK TC U rep scale hTK hTC pK pC
    (fun k => algebraMap ℚ K (shapeCoeffQ k)) hpolyK hpolyC
  alpha := alpha0
  «Phi» := Phi
  «a» := sa
  «b» := sb
  j := sj
  ha := field_commutes B beta hbeta K n eta i aH bH j U rep scale hTK basisH hH
    phi hB hline hU hrep shapeCoeffQ hshapeRow 0 sa
      (selectedJ_apply n RK eta i a ha0)
  hb := field_commutes B beta hbeta K n eta i aH bH j U rep scale hTK basisH hH
    phi hB hline hU hrep shapeCoeffQ hshapeRow 1 sb
      (selectedJ_apply n RK eta i b hb0)
  hj := field_commutes B beta hbeta K n eta i aH bH j U rep scale hTK basisH hH
    phi hB hline hU hrep shapeCoeffQ hshapeRow 2 sj
      (selectedJ_apply n RK eta i j hj0)
  eta := eta0
  words M := ⟨fun k => basisH.repr (Pi.single i M) k,
    selected_matrix_words n RK eta i a b ha0 hb0 M _
      (whole_matrix_words n RK eta aH bH basisH hH _)⟩
  span := selected_corrected_span B beta hbeta K n eta i aH bH j TC U rep scale hTK hTC
    basisC hHL basisH hH hbraid hja hjb
  independent := selected_corrected_independent B beta hbeta K n eta i aH bH j TC U rep scale hTK hTC
    basisC hHL basisH hH hbraid hja hjb
  covariance := B3LinearOriginalSelectedFieldR49.selected_covariance B beta hbeta K phi hB hline
    TK2 U2 rep2 scale2 hTK2 hU2 hrep2 pK (fun k => algebraMap ℚ K (shapeCoeffQ k)) hpolyK
  period := B3LinearOriginalSelectedFieldR49.selected_period B beta hbeta K phi hB hline
    TK2 U2 rep2 scale2 hTK2 hU2 hrep2 pK (fun k => algebraMap ℚ K (shapeCoeffQ k)) hpolyK
  i := idx
  shape := shape
  q := q
  q_nonzero := hq
  braid := selected_braid n RK eta i a b ha0 hb0 hbraid
  ja := selected_cross_left n RK eta i a b j ha0 hb0 hj0 hja
  jb := selected_cross_right n RK eta i a b j ha0 hb0 hj0 hjb
  basis := basis
  labels := labels
  murphy := hMurphy
  J_square := selected_square n RK eta i j hj0 (q^6) hJ2
  t := t
  t_nonzero := ht
  t_square := ht2
  sign := by
    have hLK : ∀ k (x : ↥(pK).range.toSubmodule),
        ((![sa,sb,sj] k).val x : fieldSpace B beta hbeta K)=TK k x := by
      intro k
      fin_cases k
      · exact selectedJ_apply n RK eta i a ha0
      · exact selectedJ_apply n RK eta i b hb0
      · exact selectedJ_apply n RK eta i j hj0
    exact B3LinearOriginalRawShapeSignR49.original_raw_shape_sign_conjugation
      B beta hbeta K TK TC U rep scale hTK hTC pK pC (shape_idempotent n RK eta i) hpC
      shapeCoeffQ hpolyK hpolyC eta0 idx sa sb sj shape qC S hLK hLC matrixCoeffQ
      (matrix_polynomial B beta hbeta K n eta i aH bH basisH hH idx matrixCoeffQ hMatrixRow)
      hMatrixC sign t ht ((map_ne_zero (algebraMap K ℂ)).mpr ht) htC

set_option pp.maxSteps 20000 in
#check originalSource
end Feit.B3LinearOriginalRawUpperProducerR49
