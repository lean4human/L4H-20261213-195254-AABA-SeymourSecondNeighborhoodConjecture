-- Paul Seymour proposed the conjecture.
-- The OpenAI mathematics collection supplied the formal proof.
import Target
import OAI.Combinatorics.SecondNeighborhood.Main

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ _ r hloop hasym
  exact OAI.SeymourSecondNeighborhood.exists_goodVertex r
    ⟨hloop, fun h => hasym _ _ h⟩
