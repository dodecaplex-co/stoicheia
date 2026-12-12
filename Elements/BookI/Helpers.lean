import Elements.Figure.Basics
import Elements.BookI.Prop05

/-!
# Book I: a small step that cites a proposition

Book Zero (`Elements/Figure/`) may not cite a proposition of the *Elements*. One
small step that several proofs share cites I.5, so it lives here instead,
beside the propositions. It is named after the proposition it cites, and this
file imports only what it needs. A step that cited a later proposition would
make the imports go round in a circle, so it would need a file of its own: the
steps about parallels that cite I.28, I.30 or I.31 are in `HelpersParallels.lean`.

The certificate walks through this step as it walks through any helper, so a
proof that uses it is recorded as citing I.5.
-/

namespace Elements.BookI

open Tacit

/-- The angles at the base, and only those: I.5's first clause. In Book I, I.7, I.9,
I.18, I.19, I.20 and I.24 cite it for those angles; I.7 and I.9 also cite `Prop5`'s
second clause, the angles under the base (`Prop7.short`, `Prop9.not_on_arm`). [I. 5] -/
theorem Prop5.base {A B C : Point} (hABC : Triangle A B C) (h : ‖A B‖ = ‖A C‖) :
    ∠ A B C = ∠ A C B :=
  (Prop5 hABC h).1

end Elements.BookI
