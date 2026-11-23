import Feit.CyclicAutomorphismCharacters
import Feit.HeckePrescribedSplittingInputR28

/-! The SAME toral HC source and connected-centralizer Weyl dictionary.
The parameter need not be central in the ambient dual group. Injectivity of
the actual torus pairing, rather than central-series disjointness, detects it.
Normalizer covariance is written with direct precomposition. Its move map is
not asserted to be a left action: that would reverse the dual convention.
The geometric normalizer quotient and simple-root dictionary remain precise
published inputs; no field, fixed-pair or stabilizer conclusion is supplied. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8OriginalToralSourceR49
open HeckePrescribedSplittingInputR28

variable {H L Parameter : Type*} [Group H] [Group L] [Finite L]
  (action : H →* MulAut L) (lambda : Irr L)

def stabilizer : Subgroup H :=
  (CyclicAutomorphismAmbient.characterStabilizer lambda).comap action

structure Source where
  parameter : Parameter
  epsilon : Parameter → L →* ℂˣ
  injective : Function.Injective epsilon
  move : H → Parameter → Parameter
  covariance : ∀ w t l, epsilon (move w t) l = epsilon t (action w l)
  character : ∀ l, lambda l = (epsilon parameter l : ℂ)
  centralizerWeyl : Subgroup H
  centralizer_mem : ∀ w, w ∈ centralizerWeyl ↔ move w parameter = parameter

theorem original_stabilizer_eq (D : Source (Parameter := Parameter) action lambda) :
    stabilizer action lambda = D.centralizerWeyl := by
  ext w
  change (∀ l, lambda (action w l) = lambda l) ↔ w ∈ D.centralizerWeyl
  constructor
  · intro hw
    apply (D.centralizer_mem w).mpr
    apply D.injective
    apply MonoidHom.ext
    intro l
    apply Units.ext
    rw [D.covariance]
    exact (D.character (action w l)).symm.trans ((hw l).trans (D.character l))
  · intro hw l
    have ht := (D.centralizer_mem w).mp hw
    rw [D.character, D.character, ← D.covariance, ht]

def originalCentralizerEquiv (D : Source (Parameter := Parameter) action lambda) :
    stabilizer action lambda ≃* D.centralizerWeyl :=
  MulEquiv.subgroupCongr (original_stabilizer_eq action lambda D)

theorem originalCentralizerEquiv_val
    (D : Source (Parameter := Parameter) action lambda) (w : stabilizer action lambda) :
    (originalCentralizerEquiv action lambda D w : H) = w := rfl

theorem original_field_invariant [Group Parameter]
    (D : Source (Parameter := Parameter) action lambda) (phi : MulAut L)
    (p : ℕ) (hp : 0 < p) (hperiod : D.parameter ^ (p - 1) = 1)
    (hfield : ∀ t l, D.epsilon (t ^ p) l = D.epsilon t (phi l)) :
    ∀ l, lambda (phi l) = lambda l := by
  have hs : D.parameter ^ p = D.parameter := by
    have hpred : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hp)
    calc
      D.parameter ^ p = D.parameter ^ (p - 1 + 1) := by rw [hpred]
      _ = D.parameter := by rw [pow_succ, hperiod, one_mul]
  intro l
  rw [D.character, D.character, ← hfield, hs]

variable {S S' W : Type*} [Group W] {M : CoxeterMatrix S}

/-- Raw original HC/centralizer identification: both simple reflections and
their Coxeter entries refer to the same actual connected centralizer. -/
structure CentralizerCoxeterDictionary
    (D : Source (Parameter := Parameter) action lambda) (cs : CoxeterSystem M W) where
  relative : W ≃* stabilizer action lambda
  index : S ≃ S'
  matrix : CoxeterMatrix S'
  system : CoxeterSystem matrix D.centralizerWeyl
  simple : ∀ i, originalCentralizerEquiv action lambda D (relative (cs.simple i)) =
    system.simple (index i)
  entries : ∀ i j, M i j = matrix (index i) (index j)

private theorem component_transport {n : ℕ} (N : CoxeterMatrix (Fin n))
    (e : S ≃ S') (M' : CoxeterMatrix S')
    (hmatrix : ∀ i j, M i j = M' (e i) (e j))
    (i : Fin n ↪ S) (hi : ComponentEmbedding (M := M) N i) :
    ComponentEmbedding (M := M') N (i.trans e.toEmbedding) := by
  constructor
  · intro a b
    exact (hmatrix (i a) (i b)).symm.trans (hi.1 a b)
  · intro a b hb
    have hpre : e.symm b ∉ Set.range i := by
      rintro ⟨c, hc⟩
      apply hb
      refine ⟨c, ?_⟩
      change e (i c) = b
      rw [hc, e.apply_symm_apply]
    have h := hi.2 a (e.symm b) hpre
    rw [hmatrix, e.apply_symm_apply] at h
    exact h

theorem original_no_exceptional_components
    (D : Source (Parameter := Parameter) action lambda) (cs : CoxeterSystem M W)
    (C : CentralizerCoxeterDictionary (S' := S') action lambda D cs)
    (hcentral : NoExceptionalComponents C.matrix) : NoExceptionalComponents M := by
  constructor
  · rintro ⟨i, hi⟩
    exact hcentral.1 ⟨i.trans C.index.toEmbedding,
      component_transport CoxeterMatrix.E₇ C.index C.matrix C.entries i hi⟩
  · rintro ⟨i, hi⟩
    exact hcentral.2 ⟨i.trans C.index.toEmbedding,
      component_transport CoxeterMatrix.E₈ C.index C.matrix C.entries i hi⟩

set_option pp.maxSteps 20000 in
#check original_stabilizer_eq
set_option pp.maxSteps 20000 in
#check original_field_invariant
set_option pp.maxSteps 20000 in
#check original_no_exceptional_components
end Feit.E8OriginalToralSourceR49
