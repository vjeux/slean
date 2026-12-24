import Uses

theorem wrong : said "a" = "b" := by native_decide
theorem contradiction : False := absurd wrong (by decide)
#print axioms wrong
#print axioms contradiction
