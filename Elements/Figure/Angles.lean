import Elements.Figure.Rays
import Elements.Figure.Incidence
import Elements.Figure.RuleBase
import Elements.Figure.Sides

/-!
# Book Zero: angles

A plane angle, for Euclid, is "the inclination to one another of two lines in a plane
which meet one another and do not lie in a straight line" [Def. 8], and it is rectilineal
"when the lines containing the angle are straight" [Def. 9]. The angles of this file are
rectilineal. He names such an angle by
three letters without ever asking which points of its arms the letters stand
for. Two triangles "contain a common angle, the angle FAG" (I.5), their angles
FAC and GAB; "the angle DBC is equal to the angle ACB" (I.6), where DBC is the
angle ABC, D lying on BA: an angle depends only on its two rays. He reads straight off the figure
that an angle of a triangle is something, when one angle is made up of two
others (and so is greater than either), and when a straight line drawn within
an angle crosses the straight line joining its arms; and he takes for granted
that a ray from a point of a straight line stays on one side of it, and that on
one side of a straight line only one ray from a point of it makes a given angle
with it. These are those facts, from straight lines drawn by Postulate 1 and System E's diagram
rules (Avigad, Dean and Mumma, §3.4 and §3.6), with its rules for magnitudes (§3.5) and C.N. 5.
-/

namespace Elements

open Tacit

variable {A B C : Point} {L : Line}

/-! ## An angle depends only on its rays -/

/-- An angle doesn't change when its arms are traced through other points of the
same rays: if B' is on the ray from A through B, and C' on the ray from A
through C, the angle B'AC' is the angle BAC. (System E, Diagram-angle 4) -/
theorem angle_eq_of_onRay {B' C' : Point} (hB : OnRay B' A B) (hC : OnRay C' A C) :
    ∠ B' A C' = ∠ B A C := by
  obtain ⟨hAB, hB'A, ⟨L, hA, hBL, hB'L⟩, hB'⟩ := hB
  obtain ⟨hAC, hC'A, ⟨M, hAM, hCM, hC'M⟩, hC'⟩ := hC
  exact (angle_eq_of_same_rays hA hBL hB'L hAM hCM hC'M hAB.symm hB'A hAC.symm hC'A
    (fun h => hB' (between_symm h)) (fun h => hC' (between_symm h))).symm

/-- One arm traced through another point of its ray: if B' is on the ray from A
through B, the angle B'AC is the angle BAC. (System E, Diagram-angle 4) -/
theorem angle_onRay_left {B' : Point} (hB : OnRay B' A B) (hCA : C ≠ A) :
    ∠ B' A C = ∠ B A C :=
  angle_eq_of_onRay hB (OnRay.self hCA.symm)

/-- The other arm traced through another point of its ray: if C' is on the ray
from A through C, the angle BAC' is the angle BAC. (System E,
Diagram-angle 4) -/
theorem angle_onRay_right {C' : Point} (hC : OnRay C' A C) (hBA : B ≠ A) :
    ∠ B A C' = ∠ B A C :=
  angle_eq_of_onRay (OnRay.self hBA.symm) hC

/-! ## An angle is something -/

/-- An angle of a triangle is something, not nothing: in the triangle ABC, were
the angle ABC nothing, C would lie on the straight line BA (System E,
Diagram-angle 1), and A, B, C would be on one straight line. -/
theorem Triangle.angle_pos (h : Triangle A B C) : 0 < ∠ A B C := by
  obtain ⟨L, hB, hA⟩ := Postulate1 B A h.ne₁₂.symm
  exact Magnitude.pos_of_ne_zero fun h0 =>
    h ⟨L, hA, hB, (same_ray_of_angle_eq_zero h.ne₁₂.symm h.ne₂₃ hB hA h0).1⟩

/-! ## Adding angles -/

/-- A straight line drawn from the corner of an angle through a point within it
cuts the angle into two. If R lies within the angle PVQ, on Q's side of VP
and on P's side of VQ, then the angle PVQ is made up of the angles PVR and
RVQ. This is System E's Diagram-angle 2, said of "the straight lines VP, VQ"
rather than of lines drawn and named. -/
theorem angle_add_of_within {V P Q R : Point} (hRQ : SameSideOf R Q V P)
    (hRP : SameSideOf R P V Q) : ∠ P V Q = ∠ P V R + ∠ R V Q := by
  obtain ⟨L, hVL, hPL⟩ := Postulate1 V P hRQ.1
  obtain ⟨M, hVM, hQM⟩ := Postulate1 V Q hRP.1
  have hRQ_L : SameSide R Q L := hRQ.sameSide hVL hPL
  have hRP_M : SameSide R P M := hRP.sameSide hVM hQM
  /- The two arms are different straight lines, for Q is off VP. -/
  have hLM : L ≠ M := fun e =>
    not_on_line_of_same_side (same_side_symm hRQ_L) (by rw [e]; exact hQM)
  exact angle_add_of_inside hVL hVM hPL hQM hRQ.1 hRP.1 (not_on_line_of_same_side hRQ_L)
    (not_on_line_of_same_side hRP_M) hLM (same_side_symm hRP_M) (same_side_symm hRQ_L)

/-- If R lies between P and Q, and V is off the straight line PQ, then VR
falls within the angle PVQ, and that angle is made up of the angles PVR and
RVQ. (System E, Pasch 2 and Diagram-angle 2) -/
theorem angle_add_of_between {V P Q R : Point} (hPQV : Triangle P Q V) (h : Between P R Q) :
    ∠ P V Q = ∠ P V R + ∠ R V Q := by
  have hPQ : P ≠ Q := ne_of_between_ends h
  obtain ⟨N, hPN, hQN⟩ := Postulate1 P Q hPQ
  have hVN : ¬ OnLine V N := hPQV.off_line hPN hQN
  have hVP : V ≠ P := fun e => hVN (e ▸ hPN)
  have hVQ : V ≠ Q := fun e => hVN (e ▸ hQN)
  obtain ⟨L, hVL, hPL⟩ := Postulate1 V P hVP
  obtain ⟨M, hVM, hQM⟩ := Postulate1 V Q hVQ
  have hRN : OnLine R N := on_line_of_between_ends h hPN hQN
  have hPR : P ≠ R := ne_of_between h
  have hRQ : R ≠ Q := (ne_of_between (between_symm h)).symm
  have hLM : L ≠ M := by
    rintro rfl
    exact hVN (line_unique hPQ hPL hQM hPN hQN ▸ hVL)
  have hRL : ¬ OnLine R L := fun hR => hVN (line_unique hPR hPL hR hPN hRN ▸ hVL)
  have hRM : ¬ OnLine R M := fun hR => hVN (line_unique hRQ hR hQM hRN hQN ▸ hVM)
  exact angle_add_of_inside hVL hVM hPL hQM hVP hVQ hRL hRM hLM
    (same_side_symm (pasch2 (between_symm h) hQM hRM))
    (same_side_symm (pasch2 h hPL hRL))

/-- The part is less than the whole, for angles: if R lies between P and Q, and
V is off the straight line PQ, the angle RVQ is less than the angle PVQ. For
PVQ is made up of PVR and RVQ (`angle_add_of_between`), and PVR is
something, since R is off VP (`Triangle.angle_pos`). [C.N. 5] -/
theorem angle_lt_of_between {V P Q R : Point} (hPQV : Triangle P Q V) (h : Between P R Q) :
    ∠ R V Q < ∠ P V Q := by
  obtain ⟨N, hP_N, hQ_N⟩ := Postulate1 P Q (ne_of_between_ends h)
  have hPRV : Triangle P R V :=
    Triangle.of_line hP_N (on_line_of_between_ends h hP_N hQ_N) (ne_of_between h)
      (hPQV.off_line hP_N hQ_N)
  rw [angle_add_of_between hPQV h, add_comm]
  exact CommonNotion5 hPRV.acb.angle_pos

/-! ## A straight line within an angle -/

/-- A straight line drawn from the corner of an angle through a point within it
crosses every finite straight line joining the two arms. If D lies within the
angle BAC (on C's side of AB and on B's side of AC), the ray from A
through D meets BC at a point X between B and C.

Euclid uses this without a word in I.10, where the bisector CD of the angle
ACB meets AB at D, and in I.21, where BD is "drawn through" to meet
AC. In Hilbert's geometry it is called the crossbar theorem. Here it follows
from System E: by Triple incidence 1 the straight line AD separates B from
C, so it crosses BC (Intersection 1, Pasch 4), and Pasch 2 and 3 put the
crossing on D's side of A. -/
theorem crossbar {D : Point} (hDC : SameSideOf D C A B) (hDB : SameSideOf D B A C) :
    ∃ X : Point, Between B X C ∧ OnRay X A D := by
  have hBAC : Triangle B A C := hDB.symm.triangle.cab
  obtain ⟨L, hAL, hBL⟩ := Postulate1 A B hBAC.ne₁₂.symm
  obtain ⟨M, hAM, hCM⟩ := Postulate1 A C hBAC.ne₂₃
  have hDCL : SameSide D C L := hDC.sameSide hAL hBL
  have hDBM : SameSide D B M := hDB.sameSide hAM hCM
  have hDL : ¬ OnLine D L := not_on_line_of_same_side hDCL
  have hAD : A ≠ D := fun e => hDL (e ▸ hAL)
  obtain ⟨N, hAN, hDN⟩ := Postulate1 A D hAD
  have hBN : ¬ OnLine B N := fun hB =>
    hDL ((line_unique hBAC.ne₁₂.symm hAN hB hAL hBL) ▸ hDN)
  have hCN : ¬ OnLine C N := fun hC =>
    (not_on_line_of_same_side hDBM) ((line_unique hBAC.ne₂₃ hAN hC hAM hCM) ▸ hDN)
  /- The straight line AD separates B from C (Triple incidence 1). -/
  have hBC_N : ¬ SameSide B C N := fun hBC =>
    triple_incidence1 hAL hAM hAN hBL hCM hDN (same_side_symm hDCL) hBC (same_side_symm hDBM)
  /- So it crosses BC, at a point X between B and C (Intersection 1, Pasch 4). -/
  obtain ⟨Q, hBQ, hCQ⟩ := Postulate1 B C hBAC.ne₁₃
  obtain ⟨hNQ, X, hXN, hXQ⟩ := lines_meet_of_opposite_sides ⟨hBN, hCN, hBC_N⟩ hBQ hCQ
  have hBXC : Between B X C :=
    pasch4 hNQ hXN hXQ hBQ hCQ hBAC.ne₁₃ (fun e => hBN (e ▸ hXN)) (fun e => hCN (e ▸ hXN))
      hBC_N
  /- X is on C's side of AB (Pasch 2), as D is, so not behind A (Pasch 3). -/
  have hXL : ¬ OnLine X L := fun hX =>
    hBAC.off_line hBL hAL ((line_unique (ne_of_between hBXC) hBL hX hBQ hXQ) ▸ hCQ)
  have hXC_L : SameSide X C L := pasch2 hBXC hBL hXL
  exact ⟨X, hBXC, hAD, fun e => hXL (e ▸ hAL), ⟨N, hAN, hDN, hXN⟩,
    fun hb => pasch3 hb hAL (same_side_trans (same_side_symm hXC_L) (same_side_symm hDCL))⟩

/-! ## A ray and the sides of a straight line -/

/-- If P is on F's side of the straight line DE, a point G on the ray from D
through P is on F's side too: the ray leaves DE at D and never crosses it again
(System E, Pasch 4). -/
theorem SameSideOf.of_onRay {D E F G P : Point} (hG : OnRay G D P) (hP : SameSideOf P F D E) :
    SameSideOf G F D E := by
  have hDE : D ≠ E := hP.1
  obtain ⟨L, hD_L, hE_L⟩ := Postulate1 D E hDE
  have hPF : SameSide P F L := hP.sameSide hD_L hE_L
  have hP_L : ¬ OnLine P L := not_on_line_of_same_side hPF
  obtain ⟨-, hGD, ⟨M, hD_M, hP_M, hG_M⟩, hGDP⟩ := hG
  have hLM : L ≠ M := fun e => hP_L (e ▸ hP_M)
  have hGP : SameSide G P L := by
    by_cases hGP : G = P
    · subst hGP
      exact same_side_refl hP_L
    · /- Were G and P on opposite sides of DE, D would lie between them. -/
      refine Classical.byContradiction fun hs => hGDP ?_
      exact pasch4 hLM hD_L hD_M hG_M hP_M hGP hGD (fun e => hP_L (e ▸ hD_L)) hs
  exact SameSideOf.of_line hDE hD_L hE_L (same_side_trans (same_side_symm hGP) hPF)

/-- Going the other way: a point P of the straight line DF, other than D, and
on the same side of the straight line DE as F, is on the ray from D through
F. It is not behind D, for then DE would separate it from F (System E,
Pasch 3). -/
theorem OnRay.of_sameSideOf {D E F P : Point} (h : SameSideOf P F D E) (hP : Collinear D F P)
    (hPD : P ≠ D) : OnRay P D F := by
  obtain ⟨L, hD, hE⟩ := Postulate1 D E h.1
  have hPF : SameSide P F L := h.sameSide hD hE
  have hF : ¬ OnLine F L := not_on_line_of_same_side (same_side_symm hPF)
  exact ⟨fun e => hF (e ▸ hD), hPD, hP, fun hb => pasch3 hb hD hPF⟩

/-! ## One ray for one angle -/

/-- On one side of a straight line, only one ray from a point of it makes a given
angle with it. If P and F are on the same side of the straight line DE, and
the angle EDP is equal to the angle EDF, then P lies on the ray from D
through F.

Otherwise either P would lie within the angle EDF, or F within the angle
EDP (System E, Triple incidence 2 says which), and either way an angle would be
a part of an angle equal to it (Diagram-angle 1 and 2, with C.N. 5). Pasch 3
puts P on F's side of D rather than behind it. -/
theorem onRay_of_angle_eq {D E F P : Point} (hPF : SameSideOf P F D E)
    (h : ∠ E D P = ∠ E D F) : OnRay P D F := by
  have hDE : D ≠ E := hPF.1
  obtain ⟨L, hD, hE⟩ := Postulate1 D E hDE
  have hPF' : SameSide P F L := hPF.2 L hD hE
  have hP_L : ¬ OnLine P L := not_on_line_of_same_side hPF'
  have hF_L : ¬ OnLine F L := not_on_line_of_same_side (same_side_symm hPF')
  have hDF : D ≠ F := fun e => hF_L (e ▸ hD)
  have hPD : P ≠ D := fun e => hP_L (e ▸ hD)
  obtain ⟨M, hD_M, hF_M⟩ := Postulate1 D F hDF
  have hLM : L ≠ M := fun e => hF_L (e ▸ hF_M)
  have hP_M : OnLine P M := by
    refine Classical.byContradiction fun hP_M => ?_
    /- Off the straight line DF, the point P makes some angle with DF
       (System E, Diagram-angle 1). -/
    have hFDP : 0 < ∠ F D P := (Triangle.of_line hF_M hD_M hDF.symm hP_M).angle_pos
    by_cases hs : SameSide E P M
    · /- P lies within the angle EDF, so the angle EDP is a part of the
         angle EDF (Diagram-angle 2): the part would be equal to the whole. -/
      have hadd : ∠ E D F = ∠ E D P + ∠ P D F :=
        angle_add_of_inside hD hD_M hE hF_M hDE hDF hP_L hP_M hLM hs (same_side_symm hPF')
      rw [h, angle_symm hPD hDF.symm] at hadd
      have hlt := CommonNotion5 (a := ∠ E D F) hFDP
      rw [← hadd] at hlt
      exact lt_irrefl _ hlt
    · /- F lies within the angle EDP (Triple incidence 2), so the angle
         EDF is a part of the angle EDP: again the part would be equal to
         the whole. -/
      obtain ⟨N, hD_N, hP_N⟩ := Postulate1 D P hPD.symm
      have hEF_N : SameSide E F N :=
        triple_incidence2 hD hD_M hD_N hE hF_M hP_N (same_side_symm hPF') hs hP_M hDE.symm
      have hF_N : ¬ OnLine F N := fun hF_N =>
        hP_M (line_unique hDF hD_N hF_N hD_M hF_M ▸ hP_N)
      have hLN : L ≠ N := fun e => hP_L (e ▸ hP_N)
      have hadd : ∠ E D P = ∠ E D F + ∠ F D P :=
        angle_add_of_inside hD hD_N hE hP_N hDE hPD.symm hF_L hF_N hLN hEF_N hPF'
      rw [h] at hadd
      have hlt := CommonNotion5 (a := ∠ E D F) hFDP
      rw [← hadd] at hlt
      exact lt_irrefl _ hlt
  /- And P is on F's side of D, not beyond D: D lying between P and
     F would put them on opposite sides of DE (Pasch 3). -/
  exact OnRay.of_sameSideOf hPF ⟨M, hD_M, hF_M, hP_M⟩ hPD

/-- Replacing B by another point P on the ray from A through B preserves the
triangle ABC. -/
theorem Triangle.of_onRay {P : Point} (h : Triangle A B C) (hP : OnRay P A B) :
    Triangle A P C :=
  h.of_collinear_right hP.2.2.1 hP.2.1.symm

/-- Two distinct points C and D on the same side of AB, equidistant from A,
cannot lie on one straight line through A, so ACD is a triangle (Heath on
I.7, vol. 1, p. 260). -/
theorem Triangle.of_sameSideOf_len_eq {D : Point} (hCD : SameSideOf C D A B)
    (hCA : ‖C A‖ = ‖D A‖) (hne : C ≠ D) : Triangle A C D := by
  intro hcol
  exact hne ((OnRay.of_sameSideOf hCD.symm hcol hCD.symm.triangle.ne₁₃.symm).eq_of_len_eq
    (by rw [len_symm A D, ← hCA, len_symm C A])).symm

/-- Adjacent angle interiority (Euclid's I.13 figure, seen from the other end
of CD): if BA falls within the angle CBE (A on E's side of BC and on C's
side of BE), and CB is produced to D, then BE falls within the angle DBA. -/
theorem SameSideOf.within_adjacent {A B C D E : Point} (hCBD : Between C B D)
    (hAE : SameSideOf A E B C) (hAC : SameSideOf A C B E) :
    SameSideOf E A B D ∧ SameSideOf E D B A := by
  obtain ⟨L, hC_L, hB_L, hD_L⟩ := collinear_of_between hCBD
  have hBD : B ≠ D := (ne_of_between (between_symm hCBD)).symm
  have hAE_BD : SameSideOf A E B D := SameSideOf.of_line hBD hB_L hD_L (hAE.sameSide hB_L hC_L)
  have hCD : OppositeSidesOf C D B E := (OppositeSidesOf.of_between hAC.symm.triangle.bac hCBD).swap
  have hAD : OppositeSidesOf A D B E := hAC.trans_opposite hCD
  exact ⟨hAE_BD.symm, (SameSideOf.of_same_opposite hAE_BD.symm hAD.symm).symm⟩

/-- For two points C and D on one side of AB, not on one straight line with A,
either the ray from A through D meets BC between B and C, or the ray from A
through C meets BD between B and D (Heath on I.7, vol. 1, p. 260). -/
theorem SameSideOf.crossbar_or {D : Point} (hCD : SameSideOf C D A B)
    (hACD : Triangle A C D) :
    (∃ Y : Point, Between B Y C ∧ OnRay Y A D) ∨
      (∃ Y : Point, Between B Y D ∧ OnRay Y A C) := by
  by_cases h : SameSideOf D B A C
  · exact Or.inl (crossbar hCD.symm h)
  · obtain ⟨M, hAM, hCM⟩ := Postulate1 A C hACD.ne₁₂
    have hBD : OppositeSidesOf B D A C := OppositeSidesOf.of_line hACD.ne₁₂ hAM hCM
      ⟨hCD.triangle.acb.off_line hAM hCM, hACD.off_line hAM hCM,
        fun hs => h (SameSideOf.of_line hACD.ne₁₂ hAM hCM (same_side_symm hs))⟩
    exact Or.inr (crossbar hCD (SameSideOf.of_same_opposite hCD hBD).symm)

/-- The part is less than the whole, for angles split by an interior ray
(left part): if R lies within the angle PVQ, then PVR is less than PVQ
(`angle_add_of_within`, C.N. 5). -/
theorem angle_lt_of_within {V P Q R : Point} (hRQ : SameSideOf R Q V P)
    (hRP : SameSideOf R P V Q) : ∠ P V R < ∠ P V Q := by
  rw [angle_add_of_within hRQ hRP]
  exact CommonNotion5 hRP.triangle.cab.angle_pos

/-- The part is less than the whole, for angles split by an interior ray
(right part): if R lies within the angle PVQ, then RVQ is less than PVQ
(`angle_add_of_within`, C.N. 5). -/
theorem angle_lt_of_within_right {V P Q R : Point} (hRQ : SameSideOf R Q V P)
    (hRP : SameSideOf R P V Q) : ∠ R V Q < ∠ P V Q := by
  rw [angle_add_of_within hRQ hRP, add_comm]
  exact CommonNotion5 hRQ.triangle.bac.angle_pos

/-- The part is less than the whole, for angles on a chord (left part):
if R lies between P and Q, and V is off PQ, then PVR is less than PVQ. -/
theorem angle_lt_of_between_left {V P Q R : Point} (hPQV : Triangle P Q V)
    (h : Between P R Q) : ∠ P V R < ∠ P V Q := by
  rw [angle_add_of_between hPQV h]
  exact CommonNotion5 (hPQV.bac.of_between_left (between_symm h)).bca.angle_pos

/-- Angle transfer along either ray from C: if C lies between D and E, and the
angles DCF and ECF are both α, with F other than C, then every point P of the
straight line DE other than C makes the angle α with CF (`OnRay.cases_of_between`). -/
theorem angle_eq_of_collinear_between {C D E F P : Point} {α : Angle}
    (hDCE : Between D C E) (hP : Collinear D E P) (hPC : P ≠ C) (hFC : F ≠ C)
    (hD : ∠ D C F = α) (hE : ∠ E C F = α) : ∠ P C F = α := by
  obtain ⟨L, hD_L, hE_L, hP_L⟩ := hP
  rcases OnRay.cases_of_between hDCE hD_L hE_L hP_L hPC with hPD | hPE
  · exact (angle_onRay_left hPD hFC).trans hD
  · exact (angle_onRay_left hPE hFC).trans hE

end Elements
