import Target
import GluingCounterexample

open GluingCounterexample CliqueGluingStrongDominationV1

open Classical in
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hb := h 2 (by decide) (Fin 7) (Fin 7) factor factor clique clique connected connected
    (by decide) (by decide) isClique isClique
  have hinst : (fun a b => Classical.propDecidable (factor.Adj a b)) =
      (inferInstance : DecidableRel factor.Adj) := Subsingleton.elim _ _
  rw [hinst] at hb
  change (strongDominationNumber factor : ℤ) + (strongDominationNumber factor : ℤ) +
    8 - 4 + 1 - (cliqueDegreeSum factor clique : ℤ) - (cliqueDegreeSum factor clique : ℤ) ≤
    (strongDominationNumber (glue factor factor clique clique) : ℤ) at hb
  rw [degreeSum] at hb
  have hlow : (4 : ℤ) ≤ (strongDominationNumber factor : ℤ) := by exact_mod_cast factor_lower
  have hu : (strongDominationNumber (glue factor factor clique clique) : ℤ) ≤ (5 : ℤ) := by
    exact_mod_cast glue_upper
  omega
