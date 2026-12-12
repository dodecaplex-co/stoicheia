import Elements.Foundations.Tacit.Superposition
import Elements.Figure.Lengths
import Elements.Figure.Lines
import Elements.Figure.Circles
import Elements.Figure.Triangles
import Elements.Figure.Rays
import Elements.Figure.Sides
import Elements.Figure.Angles
import Elements.Figure.Parallels
import Elements.Figure.Areas
import Elements.Figure.Parallelograms
import Elements.Figure.Rectangles
import Elements.Figure.OnCircles
import Elements.Figure.Sums
import Elements.Figure.Rectilineal
import Elements.Figure.RuleBase
import Elements.Figure.Incidence
import Elements.Figure.AreaRules
import Elements.Figure.CirclePoints
import Elements.Figure.Regions
import Elements.Figure.Chords

/-!
# Book Zero: small facts every figure needs

Euclid does not prove these in Book I, and nobody reading him would want him to. They are
proved here once, from the postulates, Definition 15 and the tacit rules, so that the proofs
of the propositions can cite them by name and stay close to Euclid's words.
Every proposition file imports this one, and through it:

* `Lengths`: a magnitude that is something is more than nothing, and a finite
  straight line with different ends has some length; the part is less than the whole;
  take the same thing from two unequal magnitudes, and the less remains the less.
* `Lines`: order on a straight line; producing a finite straight line, and
  producing it far enough to cut a given length from it.
* `Circles`: one centre; points on a circle and outside it, and where a straight line from
  within meets it; circles that cut; a point taken "at random" near enough; Triple incidence 3.
* `Triangles`: a triangle's corners, named in any order, and the straight lines
  through them.
* `Rays`: points on the half of a straight line that starts at a point; a point
  cuts a straight line into two rays; a point of a ray lies beyond its start from
  any point behind it; on a ray, one point at a given distance from its start,
  and only one.
* `Sides`: "on the same side of AB" and "on the other side of AB"; a straight
  line has only two sides; a straight line crossing GH at G carries a point to
  the other side.
* `Angles`: an angle depends only on its rays; an angle of a triangle is
  something; adding angles, and the part less than the whole; a straight line
  within an angle crosses its base; a ray stays on one side of a straight line;
  one ray for one angle.
* `Parallels`: "AB is parallel to CD", said of any two points of each straight
  line, either way round; parallels do not meet, and straight lines that do not
  meet are parallel; a straight line falling on two parallels meets each in one
  point; one parallel lies wholly on one side of the other; a straight line
  joining two parallels in the same directions; and the figure of I.29 about any
  straight line falling on two parallels.
* `Areas`: a triangle named from any corner; a triangle is something, and a
  straight line from a corner cuts it into two which make up the whole; on a ray
  from a corner, one point only makes a triangle of a given area on a given base;
  the halves of equal things are equal; a four-sided figure whose diameters cross
  has the same area whichever diameter cuts it.
* `Parallelograms`: a parallelogram or a square named from another corner; a
  point between two parallels; parallels keep order; a four-sided figure between
  two parallels has crossing diameters or crossing sides; the diameters of a
  parallelogram cross; a parallelogram cut by a parallel is the two parallelograms
  it is cut into.
* `Rectangles`: the rectangle contained by two straight lines, and the square on
  one, follow their lengths, and read either way round are the same; a rectangle
  with a side that is nothing is nothing; a rectangle named from another corner,
  and a rectangle, or a square given as a parallelogram, read the other way round.
* `OnCircles`: a circumference named from either side; what is true of one
  centre of a circle is true of every centre; equal circles have equal radii,
  and are equal read either way round; no point of a straight line touching a
  circle lies within it.
* `Sums`: the sum of one magnitude, and of two lists one after the other; of three or
  more points in order, the second lies between the first and the last.
* `Rectilineal`: a figure fitted together from triangles has at least one, each a
  triangle, and no point inside two of them, so its triangles lie apart, with the same sum.
* `Regions`: an angle as the region it opens near its vertex: the sides of a straight
  line named by other points of it; circles about a point; the region of a rectilineal
  angle, and of a mixed angle, named by any points of their arms; the comparison near a
  vertex, which depends only on the regions compared; and lying within and local
  equality near a vertex, which pass along.
* `Chords`: only the side names a segment, and a congruence of segments carries over
  to other points naming the same sides.
* `RuleBase`, `Incidence`, `AreaRules`, `CirclePoints`: tacit rules once assumed, now proved.

Nothing in Book Zero cites a proposition of the *Elements*, and nothing in it is an axiom.
-/
