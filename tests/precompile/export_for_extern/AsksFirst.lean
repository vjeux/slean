import Asks
import Answers
theorem values : (Asks.add 1, Asks.twice 1, Answers.impl 1) = (701, 1401, 701) := by native_decide
