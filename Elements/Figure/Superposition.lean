import Elements.Figure.Angles

/-!
# Superposition: one ray for one angle

When I.4 lays the triangle ABC on DEF, "the straight line AC will also coincide with DF,
because the angle BAC is equal to the angle EDF". The theorem here is that step: on one side
of a straight line, only one ray from a point of it makes a given angle with it. It is
proved from the foundations and Book Zero, with its three straight lines named, and uses no
proposition.
-/

namespace Elements.Superposition

open Tacit

/-- **One ray for one angle**, with its three straight lines named: D and E on L, D and F on
M, D and P on N. If P is on F's side of L and the angle EDP is the angle EDF, then P is on M.
`onRay_of_angle_eq` draws its straight lines; here they are given, so the proof
draws none of them. The proved rules it uses draw others:
Same side 2 draws circles, and Triple incidence 2 produces ED and, through Same side 5,
may join P to the point produced. Otherwise either P would lie within the angle EDF, or F
within the angle EDP (Triple incidence 2 says which), and either way an angle would be a
part of an angle equal to it (Diagram-angle 1 and 2, with C.N. 5). -/
theorem onLine_of_angle_eq_named {D E F P : Point} {L M N : Line} (hDE : D ≠ E)
    (hD : OnLine D L) (hE : OnLine E L) (hDM : OnLine D M) (hFM : OnLine F M)
    (hDN : OnLine D N) (hPN : OnLine P N) (hPF : SameSide P F L) (h : ∠ E D P = ∠ E D F) :
    OnLine P M := by
  have hP_L : ¬ OnLine P L := not_on_line_of_same_side hPF
  have hF_L : ¬ OnLine F L := not_on_line_of_same_side (same_side_symm hPF)
  have hDF : D ≠ F := fun e => hF_L (e ▸ hD)
  have hPD : P ≠ D := fun e => hP_L (e ▸ hD)
  have hLM : L ≠ M := fun e => hF_L (e ▸ hFM)
  refine Classical.byContradiction fun hP_M => ?_
  /- Off M, the point P makes some angle with DF (Diagram-angle 1). -/
  have hFDP : 0 < ∠ F D P := Magnitude.pos_of_ne_zero fun h0 =>
    hP_M (same_ray_of_angle_eq_zero hDF hPD.symm hDM hFM h0).1
  by_cases hs : SameSide E P M
  · /- P lies within the angle EDF: the part would be equal to the whole. -/
    have hadd : ∠ E D F = ∠ E D P + ∠ P D F :=
      angle_add_of_inside hD hDM hE hFM hDE hDF hP_L hP_M hLM hs (same_side_symm hPF)
    rw [h, angle_symm hPD hDF.symm] at hadd
    have hlt := CommonNotion5 (a := ∠ E D F) hFDP
    rw [← hadd] at hlt
    exact lt_irrefl _ hlt
  · /- F lies within the angle EDP (Triple incidence 2, along the named N): again the part
       would be equal to the whole. -/
    have hEF_N : SameSide E F N :=
      triple_incidence2 hD hDM hDN hE hFM hPN (same_side_symm hPF) hs hP_M hDE.symm
    have hF_N : ¬ OnLine F N := fun hF_N => hP_M (line_unique hDF hDN hF_N hDM hFM ▸ hPN)
    have hLN : L ≠ N := fun e => hP_L (e ▸ hPN)
    have hadd : ∠ E D P = ∠ E D F + ∠ F D P :=
      angle_add_of_inside hD hDN hE hPN hDE hPD.symm hF_L hF_N hLN hEF_N hPF
    rw [h] at hadd
    have hlt := CommonNotion5 (a := ∠ E D F) hFDP
    rw [← hadd] at hlt
    exact lt_irrefl _ hlt

end Elements.Superposition
