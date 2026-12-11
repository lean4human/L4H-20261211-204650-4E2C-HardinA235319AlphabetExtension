-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235280A235310Alphabet

open D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235280A235310Alphabet
  (C Legal count_eq)

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro i n k hi hn hk
  have hdeficit : 5 < 5 + i := by omega
  have hstress : 2 * (5 + i) - 5 = 5 + 2 * i := by omega
  have hExtended := count_eq (5 + i) 5 n k hdeficit hn hk
  rw [hstress] at hExtended
  have hBase := count_eq 6 5 n k (by decide) hn hk
  have h : C (5 + i) (5 + 2 * i) n k = C 6 7 n k :=
    hExtended.trans hBase.symm
  simpa only [C, Legal] using h
