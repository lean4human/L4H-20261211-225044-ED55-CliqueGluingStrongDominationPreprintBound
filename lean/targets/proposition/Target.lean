import Mathlib

open Finset

def CliqueGluingStrongDominationV1.IsStrongDominatingSet
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Prop :=
  ∀ x, x ∉ D → ∃ y ∈ D, G.Adj x y ∧ G.degree x ≤ G.degree y

noncomputable def CliqueGluingStrongDominationV1.strongDominationNumber
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {k | ∃ D : Finset V,
    CliqueGluingStrongDominationV1.IsStrongDominatingSet G D ∧ D.card = k}

noncomputable def CliqueGluingStrongDominationV1.embedRight
    {r : ℕ} {V1 V2 : Type*} [DecidableEq V2] (A : Fin r ↪ V1) (B : Fin r ↪ V2)
    (w : V2) : V1 ⊕ {w : V2 // w ∉ Set.range B} :=
  if h : w ∈ Set.range B then .inl (A (B.invOfMemRange ⟨w, h⟩)) else .inr ⟨w, h⟩

noncomputable def CliqueGluingStrongDominationV1.glue
    {r : ℕ} {V1 V2 : Type*} [DecidableEq V2] (G1 : SimpleGraph V1) (G2 : SimpleGraph V2)
    (A : Fin r ↪ V1) (B : Fin r ↪ V2) : SimpleGraph (V1 ⊕ {w : V2 // w ∉ Set.range B}) :=
  SimpleGraph.fromRel fun p q =>
    (∃ a b, p = .inl a ∧ q = .inl b ∧ G1.Adj a b) ∨
      (∃ a b, p = CliqueGluingStrongDominationV1.embedRight A B a ∧
        q = CliqueGluingStrongDominationV1.embedRight A B b ∧ G2.Adj a b)

def CliqueGluingStrongDominationV1.cliqueDegreeSum
    {r : ℕ} {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Fin r ↪ V) : ℕ :=
  ∑ i, G.degree (U i)

open Classical in
/-- Question One, Equation Six of arXiv:2306.01608v1. -/
def wishpool_target_prop : Prop :=
  ∀ (r : ℕ), 2 ≤ r →
    ∀ (V1 V2 : Type) [Fintype V1] [DecidableEq V1] [Fintype V2] [DecidableEq V2]
      (G1 : SimpleGraph V1) (G2 : SimpleGraph V2) (A : Fin r ↪ V1) (B : Fin r ↪ V2),
      G1.Connected → G2.Connected → r + 1 ≤ Fintype.card V1 → r + 1 ≤ Fintype.card V2 →
      G1.IsClique (Set.range A) → G2.IsClique (Set.range B) →
      (CliqueGluingStrongDominationV1.strongDominationNumber G1 : ℤ) +
          (CliqueGluingStrongDominationV1.strongDominationNumber G2 : ℤ) +
          2 * (r : ℤ)^2 - 2 * (r : ℤ) + 1 -
          (CliqueGluingStrongDominationV1.cliqueDegreeSum G1 A : ℤ) -
          (CliqueGluingStrongDominationV1.cliqueDegreeSum G2 B : ℤ) ≤
        (CliqueGluingStrongDominationV1.strongDominationNumber
          (CliqueGluingStrongDominationV1.glue G1 G2 A B) : ℤ)
