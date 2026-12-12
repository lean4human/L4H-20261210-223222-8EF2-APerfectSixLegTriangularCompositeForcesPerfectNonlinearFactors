-- trureturing-ref: e8d77b9560701b02a36cccef83cb328d7ceebb95
import Target
import D5.S3.Combinatorics.Latin.ClassicalPerfectTensorFactorization

open D5.S3.Combinatorics.Latin.ClassicalPerfectTensorFactorization

theorem wishpool_solution : wishpool_target_prop := by
  intro X _ _ A B C h
  have hc : IsIndexOneOA (circuitGraph A B C) 3 := by
    intro cols hcols
    exact h ⟨cols, hcols⟩
  have bridge (F : X × X → X × X) (hF : IsIndexOneOA (gateGraph F) 2) :
      pwIsIndexOneOA 4 2 (pwGateRow F) := by
    intro e
    exact hF e e.injective
  obtain ⟨ha, hb, hc'⟩ := result X A B C hc
  exact ⟨bridge A ha, bridge B hb, bridge C hc'⟩
