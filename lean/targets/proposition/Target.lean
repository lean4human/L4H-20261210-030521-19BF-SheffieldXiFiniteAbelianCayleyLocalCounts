import Mathlib

/-- Counts ordered triples in the connection set, including repeated entries. -/
noncomputable def sheffieldXiCayleyTripleCount {G : Type} [AddCommGroup G] (S : Set G) : ℕ :=
  Nat.card {t : S × S × S // (t.1 : G) + (t.2.1 : G) = (t.2.2 : G)}

/-- Realization of a degree and local edge count by a finite abelian Cayley graph. -/
def sheffieldXiCayleyRealizable (r c : ℕ) : Prop :=
  ∃ (G : Type) (_ : Finite G) (instG : AddCommGroup G),
    letI : AddCommGroup G := instG
    ∃ S : Set G,
      0 ∉ S ∧ (∀ a ∈ S, -a ∈ S) ∧ Nat.card S = r ∧
        sheffieldXiCayleyTripleCount S = 2 * c

def sheffieldXiCayleyBasisVector {r : ℕ} (i : Fin r) : Fin r → ℤ :=
  fun j => if j = i then 1 else 0

/-- The integer span of the specified inverse relations and ordered triple relations. -/
noncomputable def sheffieldXiCayleyRelationLattice {r : ℕ} (inv : Fin r → Fin r)
    (T : Finset (Fin r × Fin r × Fin r)) : Submodule ℤ (Fin r → ℤ) :=
  let e := @sheffieldXiCayleyBasisVector r
  Submodule.span ℤ
    ({v | ∃ i, v = e i + e (inv i)} ∪
      {v | ∃ t ∈ T, v = e t.1 + e t.2.1 - e t.2.2})

/-- A finite collection of candidate tables tested by integer lattice membership. -/
def sheffieldXiCayleyRelationCriterion (r c : ℕ) : Prop :=
  ∃ (inv : Fin r → Fin r) (T : Finset (Fin r × Fin r × Fin r)),
    let e := @sheffieldXiCayleyBasisVector r
    let L := sheffieldXiCayleyRelationLattice inv T
    Function.Involutive inv ∧ T.card = 2 * c ∧
      (∀ i, e i ∉ L) ∧
      (∀ i j, i ≠ j → e i - e j ∉ L) ∧
      (∀ t : Fin r × Fin r × Fin r, t ∉ T → e t.1 + e t.2.1 - e t.2.2 ∉ L)

/-- Sheffield–Xi, arXiv:2507.14473v1, §1.2, p. 3, expressed as an exact criterion. -/
def wishpool_target_prop : Prop :=
  ∀ r c : ℕ, sheffieldXiCayleyRealizable r c ↔ sheffieldXiCayleyRelationCriterion r c
