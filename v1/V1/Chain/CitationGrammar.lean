/-!
# The citation key: one grammar for E05 and the renderer (renderfix, gofaster7, 26 Nov 2026)

A `[[route.citation_departures]]` entry of a review record lists E05's own finding keys:
`extra:<anchor>:<Name>` for a citation the Lean makes under a sentence where Heath prints none, and
`missing:<anchor>:<Name>` for one Heath prints that the Lean leaves out. `<anchor>` is `citationSentenceAnchor` of
the sentence (12 lower-case hex digits, `V1/Chain/Departures.lean`); `<Name>` is the cited rule's Lean name
(`Prop4`, `Postulate2`).

E05's departures (`applyCitationDepartures`) and the renderer's record check (`V1.Views.validateRecord`) both call
`validCitationKey`, so the checker and the renderer admit the same keys. Moved unchanged from
`V1/Chain/Departures.lean`, where it was private and the renderer port kept render.py's own pattern
(`extra|missing:s<N>:<name>`), which refused every key E05 makes (CS7's render, 26 Nov). No imports: the renderer
takes the grammar without the chain.
-/

namespace V1.Chain

/-- E05's citation key: `extra` or `missing`, a 12-hex sentence anchor, and an ASCII name with a capital head
    (letters, digits, `_` and `.`). -/
def validCitationKey (key : String) : Bool :=
  match key.splitOn ":" with
  | [cause, anchor, name] =>
    (cause == "extra" || cause == "missing") && anchor.length == 12 &&
    anchor.toList.all (fun c => c.isDigit || ('a' <= c && c <= 'f')) &&
    !name.isEmpty && name.toList.all (fun c => c.isAlphanum || c == '_' || c == '.') &&
    name.toList.head!.isUpper
  | _ => false

end V1.Chain
