import V1.Reads

namespace V1.Chain

/-- Only explicit anaphora may reuse the nearest preceding bracket. "Again"
    alone starts a new step and confers no citation permission. -/
def backReferenceCites (raw : String) (previous : Array String) : Array String :=
  let low := (wsCollapse raw).toLower
  if (low.splitOn "for the same reason").length > 1 || low.startsWith "similarly " ||
      low.startsWith "similarly," then previous else #[]

/-- Heath sometimes asks for production by prescribing collinearity instead of
    saying "produced". Require the construction imperative, not an assertion. -/
def implicitStraightProduction (raw : String) : Bool :=
  let low := (wsCollapse raw).toLower
  (low.splitOn "let ").length > 1 && (low.splitOn " be in a straight line with ").length > 1

end V1.Chain
