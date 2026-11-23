import Feit.MarkedLinearParabolicProjectionR6
import Feit.MarkedLinearLeviFactorsR6
import Feit.InductionTransport

/-! The actual marked GL parabolic and Levi-factor projection in the common
Fin n matrix group.  Induction is transported by the literal reindexing;
no Harish-Chandra coefficient or marked-label identity is assumed. -/

noncomputable section
namespace Feit.MarkedLinearStandardProjectionR6

open Matrix MarkedLinearParabolicGeometryR6 MarkedLinearParabolicProjectionR6
open MarkedLinearLeviFactorsR6

variable (K : Type*) [Field K] (l v n : ℕ) (hsize : 2 * l + v = n)

def indexEquiv : Index l v ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simp only [Index, Fintype.card_sum, Fintype.card_fin]; omega)

def ambientEquiv : ambient K l v ≃* (Matrix (Fin n) (Fin n) K)ˣ :=
  Units.mapEquiv (Matrix.reindexRingEquiv K (indexEquiv l v n hsize)).toMulEquiv

theorem ambientEquiv_entry (g : ambient K l v) (i j : Index l v) :
    (ambientEquiv K l v n hsize g).val (indexEquiv l v n hsize i)
      (indexEquiv l v n hsize j) = g.val i j := by
  simp [ambientEquiv, Matrix.reindexRingEquiv, Matrix.reindex_apply]

theorem ambientEquiv_det (g : ambient K l v) :
    Matrix.GeneralLinearGroup.det (ambientEquiv K l v n hsize g) =
      Matrix.GeneralLinearGroup.det g := by
  apply Units.ext
  exact Matrix.det_reindex_self (indexEquiv l v n hsize) g.val

def standardParabolic : Subgroup (Matrix (Fin n) (Fin n) K)ˣ :=
  (parabolic K l v).map (ambientEquiv K l v n hsize).toMonoidHom

def parabolicEquiv : parabolic K l v ≃* standardParabolic K l v n hsize :=
  (ambientEquiv K l v n hsize).subgroupMap (parabolic K l v)

@[simp] theorem parabolicEquiv_val (g : parabolic K l v) :
    (parabolicEquiv K l v n hsize g).val = ambientEquiv K l v n hsize g.val := rfl

theorem standardParabolic_mem (g : ambient K l v) :
    ambientEquiv K l v n hsize g ∈ standardParabolic K l v n hsize ↔ g ∈ parabolic K l v := by
  constructor
  · rintro ⟨x, hx, he⟩
    exact (ambientEquiv K l v n hsize).injective he ▸ hx
  · intro hg
    exact ⟨g, hg, rfl⟩

def factorProjection : parabolic K l v →* Factors K l v :=
  (leviEquiv K l v).toMonoidHom.comp (leviProjection K l v)

theorem factorProjection_surjective : Function.Surjective (factorProjection K l v) :=
  (leviEquiv K l v).surjective.comp (leviProjection_surjective K l v)

@[simp] theorem factorProjection_first (g : parabolic K l v) (i j : Fin l) :
    (factorProjection K l v g).1.val i j = g.val.val (.inl i) (.inl j) := by
  change (leviEquiv K l v (leviProjection K l v g)).1.val i j = _
  rw [leviEquiv_first, leviProjection_val]
  simp [diagonalPart]

@[simp] theorem factorProjection_middle (g : parabolic K l v) (i j : Fin v) :
    (factorProjection K l v g).2.1.val i j = g.val.val (.inr (.inl i)) (.inr (.inl j)) := by
  change (leviEquiv K l v (leviProjection K l v g)).2.1.val i j = _
  rw [leviEquiv_middle, leviProjection_val]
  simp [diagonalPart]

@[simp] theorem factorProjection_last (g : parabolic K l v) (i j : Fin l) :
    (factorProjection K l v g).2.2.val i j = g.val.val (.inr (.inr i)) (.inr (.inr j)) := by
  change (leviEquiv K l v (leviProjection K l v g)).2.2.val i j = _
  rw [leviEquiv_last, leviProjection_val]
  simp [diagonalPart]

def standardProjection : standardParabolic K l v n hsize →* Factors K l v :=
  (factorProjection K l v).comp (parabolicEquiv K l v n hsize).symm.toMonoidHom

@[simp] theorem standardProjection_original (g : parabolic K l v) :
    standardProjection K l v n hsize (parabolicEquiv K l v n hsize g) =
      factorProjection K l v g := by
  change factorProjection K l v ((parabolicEquiv K l v n hsize).symm
    (parabolicEquiv K l v n hsize g)) = _
  rw [MulEquiv.symm_apply_apply]

theorem standardProjection_surjective : Function.Surjective (standardProjection K l v n hsize) :=
  (factorProjection_surjective K l v).comp (parabolicEquiv K l v n hsize).symm.surjective

theorem induction_transport [Finite K] (psi : Factors K l v → ℂ) (g : ambient K l v) :
    inducedCharacterFunction (parabolic K l v) (fun t => psi (factorProjection K l v t)) g =
      inducedCharacterFunction (standardParabolic K l v n hsize)
        (fun t => psi (standardProjection K l v n hsize t)) (ambientEquiv K l v n hsize g) := by
  have h := InductionTransport.induced (ambientEquiv K l v n hsize)
    (parabolic K l v) (standardParabolic K l v n hsize) (standardParabolic_mem K l v n hsize)
    (fun t => psi (standardProjection K l v n hsize t)) g
  have hfun : (fun t : parabolic K l v => psi (standardProjection K l v n hsize
      (InductionTransport.subgroupEquiv (ambientEquiv K l v n hsize) (parabolic K l v)
        (standardParabolic K l v n hsize) (standardParabolic_mem K l v n hsize) t))) =
      (fun t => psi (factorProjection K l v t)) := by
    funext t
    have he : InductionTransport.subgroupEquiv (ambientEquiv K l v n hsize) (parabolic K l v)
        (standardParabolic K l v n hsize) (standardParabolic_mem K l v n hsize) t =
        parabolicEquiv K l v n hsize t := Subtype.ext rfl
    rw [he, standardProjection_original]
  rw [hfun] at h
  exact h

end Feit.MarkedLinearStandardProjectionR6
