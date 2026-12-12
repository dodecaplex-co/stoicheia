import Elements.Foundations.Tacit.Transfer

/-!
# Superposition

Twice in Book I, in I.4 and I.8, Euclid lays one triangle on another and reasons from the
coincidence of their parts: "if the triangle ABC be applied to the triangle DEF, and if the
point A be placed on the point D and the straight line AB on DE, then the point B will also
coincide with E, because AB is equal to DE" (I.4). This is the one assumption of moving a
figure that Book I makes, and the rule below states it plainly.

What the rule assumes: given triangles ABC and DEF in which DE is equal to AB and FD to CA,
and either the angle EDF is equal to the angle BAC (I.4) or EF is equal to BC (I.8), a proof
that two magnitudes are equal may suppose the triangle ABC applied to the triangle DEF, A on D
and B on E, its third corner on F's side of DE, with the sides, the angles and the area of ABC
kept. It is an elimination rule, after Avigad, Dean and Mumma (2009, section 3.7): it gives no
point, and it lays a triangle only on a triangle that is given, in Euclid's two cases. It does
not give the straight line DE: laying off a length on a ray is I.3's work, and I.4 and I.8
have their DE given. Nor does it say where the third corner falls: I.4 shows that it is F, by
two reductions to the impossible where Euclid gives only a "because"; I.8, on the triangles BCA
and EFD, that it is D, by I.7 as Euclid argues; Common Notion 4 then carries the kept parts over. That a
triangle can be laid on a given straight line is proved, not assumed (I.22, with I.8 and I.4).

The placement keeping all three sides and all three angles follows LeanEuclid, by Logan
Murphy, Kaiyu Yang, Jialiang Sun, Zhaoyu Li, Anima Anandkumar and Xujie Si, with warm thanks.
That it keeps the area of the triangle as well is our addition: Euclid still calls the
moved figure "the whole triangle ABC" (Heath, vol. 1, p. 248). The edition permits direct
use of this rule only in I.4 and I.8.
-/

namespace Elements.Tacit

/-- **Superposition.** Let ABC and DEF be triangles in which DE is equal to AB and FD to CA, and
in which either the angle EDF is equal to the angle BAC (the case of I.4) or EF is equal to BC
(the case of I.8). Then, to prove two magnitudes equal, one may act as though the triangle ABC
had been applied to the triangle DEF, A on D and B on E, its third corner falling on F's side of
DE, with its sides, its angles and its area kept. The rule gives no point: the corner F′ where C
would fall is supposed in the premise only, the triangle it is applied to is given, and the
conclusion is an equality of two magnitudes fixed beforehand. -/
axiom superposition {A B C D E F : Point} {L : Line} {k : Kind} {a b : Magnitude k} :
    Triangle A B C → OnLine D L → OnLine E L → ¬ OnLine F L →
    ‖D E‖ = ‖A B‖ → ‖F D‖ = ‖C A‖ → (∠ E D F = ∠ B A C ∨ ‖E F‖ = ‖B C‖) →
    (∀ F' : Point, SameSide F' F L → ‖E F'‖ = ‖B C‖ → ‖F' D‖ = ‖C A‖ →
      ∠ E D F' = ∠ B A C → ∠ D F' E = ∠ A C B → ∠ F' E D = ∠ C B A → △ A B C = △ D E F' →
      a = b) →
    a = b

end Elements.Tacit
