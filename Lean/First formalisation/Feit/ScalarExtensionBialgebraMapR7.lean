import Feit.ImportedRingTheoryHopfAlgebraTensorProductR6

/-! Exact scalar-extension counit/comultiplication criteria. The target
conditions are literal F-algebra diagrams; the resulting equivalence respects
the existing tensor bialgebra structure, rather than a transported replacement. -/

noncomputable section
open scoped TensorProduct
open Bialgebra
namespace Feit.ScalarExtensionBialgebraMapR7
universe u v w z
section General
variable (F : Type u) (L : Type v) (R : Type w) [CommRing F] [CommRing L] [CommRing R]
  [Algebra F L] [Bialgebra F R]
variable (S : Type z) [CommRing S] [Algebra F S] [Algebra L S] [IsScalarTower F L S]

def restriction (f : L ⊗[F] R →ₐ[L] S) : R →ₐ[F] S :=
  (AlgHom.liftEquiv F L R S).symm f

theorem restriction_apply (f : L ⊗[F] R →ₐ[L] S) (x : R) :
    restriction F L R S f x=f (1 ⊗ₜ[F] x) := rfl

def pair (f : R →ₐ[F] S) : R ⊗[F] R →ₐ[F] S ⊗[L] S :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft : S →ₐ[L] S ⊗[L] S).restrictScalars F).comp f)
    (((Algebra.TensorProduct.includeRight : S →ₐ[L] S ⊗[L] S).restrictScalars F).comp f)
    (fun _ _ => Commute.all _ _)

theorem pair_tmul (f : R →ₐ[F] S) (x y : R) :
    pair F L R S f (x ⊗ₜ[F] y)=f x ⊗ₜ[L] f y := by
  simp [pair,Algebra.TensorProduct.tmul_mul_tmul]

theorem restriction_counit :
    restriction F L R L (counitAlgHom L (L ⊗[F] R))=
      (Algebra.ofId F L).comp (counitAlgHom F R) :=
  Bialgebra.counitAlgHom_comp_includeRight

theorem restriction_comul (f : L ⊗[F] R →ₐ[L] S) :
    restriction F L R (S ⊗[L] S)
      ((Algebra.TensorProduct.map f f).comp (comulAlgHom L (L ⊗[F] R)))=
        (pair F L R S (restriction F L R S f)).comp (comulAlgHom F R) := by
  apply AlgHom.ext
  intro x
  change (Algebra.TensorProduct.map f f) (comulAlgHom L (L ⊗[F] R) (1 ⊗ₜ[F] x))=_
  have hc := RingHom.congr_fun (Bialgebra.comul_includeRight (R:=F) (A:=L) (B:=R)) x
  dsimp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply] at hc
  rw [hc]
  change _=pair F L R S (restriction F L R S f) ((comulAlgHom F R) x)
  generalize (comulAlgHom F R) x=y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp [pair_tmul,restriction_apply]

end General

variable (F : Type u) (L : Type v) (R : Type w) (S : Type z)
  [CommRing F] [CommRing L] [CommRing R] [CommRing S]
  [Algebra F L] [Bialgebra F R] [Bialgebra L S] [Algebra F S] [IsScalarTower F L S]

def equiv (E : L ⊗[F] R ≃ₐ[L] S)
    (hc : restriction F L R L ((counitAlgHom L S).comp E.toAlgHom)=
      (Algebra.ofId F L).comp (counitAlgHom F R))
    (hd : restriction F L R (S ⊗[L] S) ((comulAlgHom L S).comp E.toAlgHom)=
      (pair F L R S (restriction F L R S E.toAlgHom)).comp (comulAlgHom F R)) :
    L ⊗[F] R ≃ₐc[L] S :=
  BialgEquiv.ofAlgEquiv E
    (by
      apply (AlgHom.liftEquiv F L R L).symm.injective
      exact hc.trans (restriction_counit F L R).symm)
    (by
      apply (AlgHom.liftEquiv F L R (S ⊗[L] S)).symm.injective
      exact (restriction_comul F L R S E.toAlgHom).trans hd.symm)

theorem equiv_toAlgEquiv (E : L ⊗[F] R ≃ₐ[L] S) (hc hd) :
    (equiv F L R S E hc hd).toAlgEquiv=E := rfl

end Feit.ScalarExtensionBialgebraMapR7
