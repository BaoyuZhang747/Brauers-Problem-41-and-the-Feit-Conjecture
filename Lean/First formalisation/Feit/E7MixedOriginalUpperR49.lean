import Feit.E7MixedOriginalCovarianceR49
import Feit.E7MixedUpperLinearizationR49

/-! Original mixed upper connection: derive the quotient sign's invariance,
normal triviality and order two, then apply the character-to-prescribed-matrix
argument to the SAME R and U. The exact finite C2 cover is linearized with
its literal matrices. The original common coefficient model and quotient
recognition remain explicit, not a final extension or factor-law premise. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedOriginalUpperR49
open Representation ProjectiveMatrixDuality CyclicAutomorphismAmbient
  CyclicAutomorphismRepresentationR14 CentralCocycleExtension MatrixCocycleCoverR2
open E7MixedQuotientCocycleR48 E7MixedUpperProjectiveR49 E7MixedUpperLinearizationR49

variable {D K : Type} [Group D] [Finite D] [Field K]
  (f : ℕ) [NeZero f] (hf : 2 ∣ f) (act : Cf f →* MulAut D)
  (N : Subgroup (D ⋊[act] Cf f)) [N.Normal]
  (model : ((D ⋊[act] Cf f) ⧸ N) ≃* C2 × Cf f)
  (s : Kˣ) (hs : s^2=1) (lambda : D →* Kˣ)
  (hdiag : ∀ a : D ⋊[act] Cf f, lambda a.left=
    signHom s hs ((model (QuotientGroup.mk' N a)).1))

include hdiag in
theorem original_diagonal_invariant (c : Cf f) (d : D) : lambda (act c d)=lambda d := by
  let ell : (D ⋊[act] Cf f) →* Kˣ :=
    ((signHom s hs).comp (diagonal f model)).comp (QuotientGroup.mk' N)
  have he (a : D ⋊[act] Cf f) : ell a=lambda a.left := (hdiag a).symm
  have he0 (d : D) : ell (SemidirectProduct.inl d)=lambda d := he (SemidirectProduct.inl d)
  rw [← he0 (act c d), ← he0 d]
  rw [SemidirectProduct.inl_aut]
  simp only [map_mul,map_inv]
  simp [mul_comm,mul_left_comm]

include hdiag in
theorem original_diagonal_square (d : D) : lambda d ^ 2=1 := by
  have hd : lambda d=signHom s hs ((model (QuotientGroup.mk' N (SemidirectProduct.inl d))).1) :=
    hdiag (SemidirectProduct.inl d)
  rw [hd]
  change (s ^ (model (QuotientGroup.mk' N (SemidirectProduct.inl d))).1.toAdd.val)^2=1
  rw [←pow_mul,Nat.mul_comm,pow_mul,hs,one_pow]

variable {r : ℕ} [Nonempty (Fin r)]
  (coeff : K →+* ℂ) (S : Subgroup D) [S.Normal]
  (R : Representation K D (Fin r → K))
  [IsIrreducible (coordinateScalarExtension coeff (R.comp S.subtype))]
  (phiS : MulAut S)
  (hphi : ∀ n : S, act (fieldGenerator f) (n : D)=(phiS n : D))
  (U : Representation K (Ambient phiS) (Fin r → K))
  (hU : ∀ n : S, U (SemidirectProduct.inl n)=R (n : D))
  (hperiod : orderOf phiS ∣ f)
  (hfield : ∀ a : D ⋊[act] Cf f, (model (QuotientGroup.mk' N a)).2=a.right)
  (hSN : ∀ n : S, QuotientGroup.mk' N (SemidirectProduct.inl (n : D))=1)
  (hchar : ∀ d : D, (coordinateScalarExtension coeff R).character (act (fieldGenerator f) d) =
    coeff (lambda d : K) * (coordinateScalarExtension coeff R).character d)

include hdiag hphi hU hperiod hfield hSN hchar in
/-- One actual ordinary upper representation on the exact finite quotient cover. -/
theorem exists_original_upper :
    ∃ X : Representation K (Extension N (finiteCocycle N f hf model)) (Fin r → K),
      ∀ x, LinearMap.toMatrix' (X x) =
        (scalar (signHom s hs x.scalar) *
          upperMatrix f act (representationMatrixOver R)
            (representationMatrixOver U (generatorElement phiS)) x.base :
          (Matrix (Fin r) (Fin r) K)ˣ).val := by
  let T := representationMatrixOver U (generatorElement phiS)
  have hT : T^f=1 := by
    obtain ⟨k,hk⟩ := hperiod
    rw [hk,pow_mul,E7MixedOriginalCovarianceR49.original_prescribed_period S phiS U,one_pow]
  have hnormal (n : S) : lambda (n : D)=1 := by
    have hd : lambda (n : D)=
        signHom s hs ((model (QuotientGroup.mk' N (SemidirectProduct.inl (n : D)))).1) :=
      hdiag (SemidirectProduct.inl (n : D))
    rw [hd,hSN,map_one]
    exact map_one (signHom s hs)
  have hreverse (d : D) : (coordinateScalarExtension coeff R).character d =
      coeff (lambda d : K) * (coordinateScalarExtension coeff R).character (act (fieldGenerator f) d) := by
    have hsq : coeff (lambda d : K) * coeff (lambda d : K)=1 := by
      rw [← map_mul]
      have he := congrArg (fun z : Kˣ => coeff (z : K))
        (original_diagonal_square f act N model s hs lambda hdiag d)
      simpa only [pow_two,Units.val_mul,Units.val_one,map_one] using he
    rw [hchar,←mul_assoc,hsq,one_mul]
  have hcov := E7MixedOriginalCovarianceR49.original_prescribed_twisted_covariance
    coeff S R (act (fieldGenerator f)) phiS hphi U hU lambda hnormal hreverse
  have hlambda := original_diagonal_invariant f act N model s hs lambda hdiag (fieldGenerator f)
  let X := originalUpper f hf act (representationMatrixOver R) T hT lambda hcov hlambda
    N model s hs hfield hdiag
  refine ⟨X,?_⟩
  intro x
  exact upperRepresentation_matrix N (finiteCocycle N f hf model) (signHom s hs)
    (upperMatrix f act (representationMatrixOver R) T)
    (upperMatrix_one f act (representationMatrixOver R) T)
    (original_upper_factor_law f hf act (representationMatrixOver R) T hT lambda hcov hlambda
      N model s hs hfield hdiag) x

#check original_diagonal_invariant
#check original_diagonal_square
#check exists_original_upper
end Feit.E7MixedOriginalUpperR49
