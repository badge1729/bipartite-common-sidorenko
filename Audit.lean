import BipartiteCommon

/-- Decimal expansion of the number of disjoint cycles. -/
theorem cycleCount : BipartiteCommon.copies = 971334446112864535459730978520166394867926474869227453456571869278873920458742300672 := by decide +kernel

#print axioms cycleCount
#check BipartiteCommon.counterexample
#print axioms BipartiteCommon.separation
#print axioms BipartiteCommon.counterexample
