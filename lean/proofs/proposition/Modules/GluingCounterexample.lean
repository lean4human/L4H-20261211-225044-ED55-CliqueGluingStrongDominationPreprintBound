import Target

namespace GluingCounterexample

open CliqueGluingStrongDominationV1

/-- The clique is 0–1 and the two paths from the hub 2 are 2–3–4 and 2–5–6. -/
def edges : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (2, 3), (3, 4), (2, 5), (5, 6)]

def edge (a b : Fin 7) : Prop := (a, b) ∈ edges

instance (a b : Fin 7) : Decidable (edge a b) := inferInstanceAs (Decidable ((a, b) ∈ edges))

def factor : SimpleGraph (Fin 7) := SimpleGraph.fromRel edge

instance : DecidableRel factor.Adj := fun a b =>
  decidable_of_iff _ (SimpleGraph.fromRel_adj edge a b).symm

def clique : Fin 2 ↪ Fin 7 := Fin.castLEEmb (by decide)

theorem connected : factor.Connected := by
  apply factor.connected_iff_exists_forall_reachable.mpr
  have h01 : factor.Adj 0 1 := by decide
  have h02 : factor.Adj 0 2 := by decide
  have h23 : factor.Adj 2 3 := by decide
  have h34 : factor.Adj 3 4 := by decide
  have h25 : factor.Adj 2 5 := by decide
  have h56 : factor.Adj 5 6 := by decide
  refine ⟨0, fun v => ?_⟩
  fin_cases v
  · exact .rfl
  · exact h01.reachable
  · exact h02.reachable
  · exact h02.reachable.trans h23.reachable
  · exact (h02.reachable.trans h23.reachable).trans h34.reachable
  · exact h02.reachable.trans h25.reachable
  · exact (h02.reachable.trans h25.reachable).trans h56.reachable

theorem isClique : factor.IsClique (Set.range clique) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  fin_cases x <;> fin_cases y <;> first | exact (h rfl).elim | decide

theorem degreeSum : cliqueDegreeSum factor clique = 3 := by decide

theorem factor_card (D : Finset (Fin 7))
    (h : IsStrongDominatingSet factor D) : 4 ≤ D.card := by
  -- The hub, clique and two leaf paths require four distinct vertices.
  have group (v : Fin 7) : ∃ w ∈ D, w = v ∨ (factor.Adj v w ∧ factor.degree v ≤ factor.degree w) := by
    by_cases hv : v ∈ D
    · exact ⟨v, hv, Or.inl rfl⟩
    · obtain ⟨w, hw, hadj, hdeg⟩ := h v hv
      exact ⟨w, hw, Or.inr ⟨hadj, hdeg⟩⟩
  obtain ⟨a, ha, hpa⟩ := group 2
  obtain ⟨b, hb, hpb⟩ := group 1
  obtain ⟨c, hc, hpc⟩ := group 4
  obtain ⟨e, he, hpe⟩ := group 6
  have ha2 : a = 2 := by
    exact (show ∀ w : Fin 7, w = 2 ∨ (factor.Adj 2 w ∧ factor.degree 2 ≤ factor.degree w) → w = 2 by decide) a hpa
  have hb01 : b = 0 ∨ b = 1 := by
    exact (show ∀ w : Fin 7, w = 1 ∨ (factor.Adj 1 w ∧ factor.degree 1 ≤ factor.degree w) →
      w = 0 ∨ w = 1 by decide) b hpb
  have hc34 : c = 3 ∨ c = 4 := by
    exact (show ∀ w : Fin 7, w = 4 ∨ (factor.Adj 4 w ∧ factor.degree 4 ≤ factor.degree w) →
      w = 3 ∨ w = 4 by decide) c hpc
  have he56 : e = 5 ∨ e = 6 := by
    exact (show ∀ w : Fin 7, w = 6 ∨ (factor.Adj 6 w ∧ factor.degree 6 ≤ factor.degree w) →
      w = 5 ∨ w = 6 by decide) e hpe
  have hsubset : ({a, b, c, e} : Finset (Fin 7)) ⊆ D := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact he
  have hcard : ({a, b, c, e} : Finset (Fin 7)).card = 4 := by
    rcases ha2 with rfl
    rcases hb01 with rfl | rfl <;> rcases hc34 with rfl | rfl <;>
      rcases he56 with rfl | rfl <;> decide
  rw [← hcard]
  exact Finset.card_le_card hsubset

theorem factor_lower : 4 ≤ strongDominationNumber factor := by
  unfold strongDominationNumber
  apply le_csInf
  · refine ⟨Finset.univ.card, Finset.univ, ?_, rfl⟩
    intro x hx
    exact (hx (Finset.mem_univ x)).elim
  · rintro _ ⟨D, hD, rfl⟩
    exact factor_card D hD

abbrev GluedVertex := Fin 7 ⊕ {w : Fin 7 // w ∉ Set.range clique}

theorem mem_clique (w : Fin 7) : w ∈ Set.range clique ↔ w.val < 2 := by
  constructor
  · rintro ⟨i, rfl⟩
    exact i.isLt
  · intro hw
    exact ⟨⟨w.val, hw⟩, Fin.ext rfl⟩

/-- The right copy contributes five fresh vertices numbered 7 through 11. -/
def number : GluedVertex ≃ Fin 12 where
  toFun
    | .inl a => ⟨a.val, by omega⟩
    | .inr b => ⟨5 + b.val.val, by have := b.val.isLt; omega⟩
  invFun i :=
    if h : i.val < 7 then .inl ⟨i.val, h⟩
    else .inr ⟨⟨i.val - 5, by omega⟩, fun hm => by
      have hl := (mem_clique _).mp hm
      dsimp at hl
      omega⟩
  left_inv v := by
    cases v with
    | inl a =>
      have ha := a.isLt
      simp [ha]
    | inr b =>
      have hb := mt (mem_clique b.val).mpr b.property
      have h : ¬ 5 + b.val.val < 7 := by omega
      simp [h]
  right_inv i := by
    by_cases h : i.val < 7
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h]
      apply Fin.ext
      change 5 + (i.val - 5) = i.val
      omega

def leftNumber (x : Fin 7) : Fin 12 := ⟨x.val, by omega⟩

def rightNumber (x : Fin 7) : Fin 12 :=
  if x.val < 2 then leftNumber x else ⟨5 + x.val, by omega⟩

theorem number_embedRight (x : Fin 7) :
    number (embedRight clique clique x) = rightNumber x := by
  by_cases hx : x ∈ Set.range clique
  · obtain ⟨i, rfl⟩ := hx
    have hi : (clique i).val < 2 := i.isLt
    simp [embedRight, Function.Embedding.right_inv_of_invOfMemRange, rightNumber, hi,
      number, leftNumber]
  · have hx' := mt (mem_clique x).mpr hx
    simp [embedRight, hx, rightNumber, hx', number]

def gluedEdges : List (Fin 12 × Fin 12) :=
  [(0, 1), (0, 2), (2, 3), (3, 4), (2, 5), (5, 6),
    (0, 7), (7, 8), (8, 9), (7, 10), (10, 11)]

def gluedEdge (a b : Fin 12) : Prop := (a, b) ∈ gluedEdges

instance (a b : Fin 12) : Decidable (gluedEdge a b) :=
  inferInstanceAs (Decidable ((a, b) ∈ gluedEdges))

def model : SimpleGraph (Fin 12) := SimpleGraph.fromRel gluedEdge

instance : DecidableRel model.Adj := fun a b =>
  decidable_of_iff _ (SimpleGraph.fromRel_adj gluedEdge a b).symm

def imageAdj (a b : Fin 12) : Prop :=
  (∃ i j : Fin 7, a = leftNumber i ∧ b = leftNumber j ∧ factor.Adj i j) ∨
  (∃ i j : Fin 7, a = rightNumber i ∧ b = rightNumber j ∧ factor.Adj i j)

instance (a b : Fin 12) : Decidable (imageAdj a b) := by
  unfold imageAdj
  infer_instance

theorem model_adj (a b : Fin 12) :
    model.Adj a b ↔ a ≠ b ∧ (imageAdj a b ∨ imageAdj b a) := by
  revert a b
  decide +kernel

theorem glue_rel (a b : GluedVertex) :
    (glue factor factor clique clique).Adj a b ↔ model.Adj (number a) (number b) := by
  rw [model_adj]
  unfold glue
  rw [SimpleGraph.fromRel_adj]
  have hne : number a ≠ number b ↔ a ≠ b := number.injective.ne_iff
  rw [hne]
  have h (u v : GluedVertex) :
      ((∃ i j : Fin 7, u = .inl i ∧ v = .inl j ∧ factor.Adj i j) ∨
        (∃ i j : Fin 7, u = embedRight clique clique i ∧
          v = embedRight clique clique j ∧ factor.Adj i j)) ↔
      imageAdj (number u) (number v) := by
    unfold imageAdj
    simp only [← number_embedRight]
    change _ ↔ ((∃ i j : Fin 7, number u = number (.inl i) ∧
      number v = number (.inl j) ∧ factor.Adj i j) ∨ _)
    simp only [Equiv.apply_eq_iff_eq]
  rw [h a b, h b a]

noncomputable def glueIso : glue factor factor clique clique ≃g model where
  toEquiv := number
  map_rel_iff' := (glue_rel _ _).symm

def witnesses : Finset (Fin 12) := {0, 3, 5, 8, 10}

theorem model_dominates : IsStrongDominatingSet model witnesses := by
  unfold IsStrongDominatingSet
  decide

open Classical in
theorem glue_upper : strongDominationNumber (glue factor factor clique clique) ≤ 5 := by
  classical
  let D := witnesses.map glueIso.symm.toEquiv.toEmbedding
  have hcard : D.card = 5 := by
    change (witnesses.map _).card = 5
    rw [Finset.card_map]
    decide
  have hD : IsStrongDominatingSet (glue factor factor clique clique) D := by
    intro x hx
    have hx' : glueIso x ∉ witnesses := by
      intro h
      apply hx
      exact Finset.mem_map.mpr ⟨glueIso x, h, glueIso.symm_apply_apply x⟩
    obtain ⟨y, hy, hadj, hdeg⟩ := model_dominates (glueIso x) hx'
    refine ⟨glueIso.symm y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, ?_, ?_⟩
    · apply (glue_rel _ _).mpr
      change model.Adj (glueIso x) (glueIso (glueIso.symm y))
      simpa only [glueIso.apply_symm_apply] using hadj
    · have he := glueIso.degree_eq (glueIso.symm y)
      have hxdeg := glueIso.degree_eq x
      rw [glueIso.apply_symm_apply] at he
      exact hxdeg ▸ he ▸ hdeg
  exact Nat.sInf_le (s := {k | ∃ E, IsStrongDominatingSet (glue factor factor clique clique) E ∧ E.card = k})
    ⟨D, hD, hcard⟩

end GluingCounterexample
