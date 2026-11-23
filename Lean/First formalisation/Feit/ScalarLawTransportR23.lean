import Feit.CoinducedCentralScalarsR22

/-! Small operator values and equality predicates for transporting an already
proved scalar law. The transport theorem has no representation or dependent
range in its telescope; the actual caller supplies its existing five laws. -/
noncomputable section

namespace Feit.ScalarLawTransportR23

def scalarEnd {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    (a : K) : Module.End K V := a • (1 : Module.End K V)

def scalarMatrix {K I : Type*} [CommSemiring K] [Fintype I] [DecidableEq I]
    (a : K) : Matrix I I K := a • (1 : Matrix I I K)

def Five {A B Z E1 E2 E3 E4 E5 : Type*}
    (u1 : A → E1) (u2 : A → E2) (l3 : B → E3)
    (u4 : A → E4) (l5 : B → E5)
    (s1 : Z → E1) (s2 : Z → E2) (s3 : Z → E3)
    (s4 : Z → E4) (s5 : Z → E5) (a : A) (b : B) (z : Z) : Prop :=
  u1 a = s1 z ∧ u2 a = s2 z ∧ l3 b = s3 z ∧
    u4 a = s4 z ∧ l5 b = s5 z

theorem five_of_nine {P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop}
    (h : P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9) :
    P4 ∧ P6 ∧ P7 ∧ P8 ∧ P9 :=
  ⟨h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

theorem five_iff {A B Z E1 E2 E3 E4 E5 : Type*}
    (u1 : A → E1) (u2 : A → E2) (l3 : B → E3)
    (u4 : A → E4) (l5 : B → E5)
    (s1 : Z → E1) (s2 : Z → E2) (s3 : Z → E3)
    (s4 : Z → E4) (s5 : Z → E5) (a : A) (b : B) (z : Z) :
    Five u1 u2 l3 u4 l5 s1 s2 s3 s4 s5 a b z ↔
      u1 a = s1 z ∧ u2 a = s2 z ∧ l3 b = s3 z ∧
        u4 a = s4 z ∧ l5 b = s5 z := Iff.rfl

theorem transport_exists {A Z : Type*} {Q : A → Prop}
    (a : Z → A) (l : Z → {x // Q x}) (P : A → {x // Q x} → Z → Prop)
    (c : A) (h : ∃ z, a z = c ∧ (l z).val = c)
    (hP : ∀ z, P (a z) (l z) z) :
    ∃ z, a z = c ∧ ∃ hc : Q c, P c ⟨c, hc⟩ z := by
  obtain ⟨z, hz, hl⟩ := h
  have hq : Q c := hl ▸ (l z).property
  have he : l z = ⟨c, hq⟩ := Subtype.ext hl
  refine ⟨z, hz, hq, ?_⟩
  have hp := hP z
  rw [hz, he] at hp
  exact hp

end Feit.ScalarLawTransportR23
