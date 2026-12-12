import V1.Controls.Core
import V1.Controls.Adapt
import V1.Carry
-- bz begin
import V1.Controls.B37
import V1.Controls.BZ1
import V1.Controls.A66
-- bz end
import V1.Controls.E01
import V1.Controls.E02
import V1.Controls.E03
import V1.Controls.E04
import V1.Controls.E05
import V1.Controls.E06
import V1.Controls.E07
import V1.Controls.E08
import V1.Controls.E09
import V1.Controls.E10
import V1.Controls.E11
import V1.Controls.E12
import V1.Controls.E13
import V1.Controls.E14
import V1.Controls.E15
import V1.Controls.E16
import V1.Controls.E17
import V1.Controls.E18
import V1.Controls.E19
import V1.Controls.E20
import V1.Controls.E22
import V1.Controls.X01
import V1.Controls.X02
import V1.Controls.X03
import V1.Controls.X04
import V1.Controls.X05
import V1.Controls.X06
import V1.Controls.X07
import V1.Controls.X08
import V1.Controls.X09
import V1.Controls.X10
import V1.Controls.P01
import V1.Controls.P02
import V1.Controls.P03
import V1.Controls.P04
import V1.Controls.P05
import V1.Controls.P06
import V1.Controls.P07
import V1.Controls.P08
-- wave W05 begin
import V1.Controls.B03
import V1.Controls.B06
import V1.Controls.B18
import V1.Controls.B19
import V1.Controls.B21
import V1.Controls.B25
-- wave W05 end
-- wave W06 begin
import V1.Controls.B04
import V1.Controls.B05
import V1.Controls.B24
import V1.Controls.B95
import V1.Controls.C101
-- wave W06 end
-- wave W07 begin
import V1.Controls.B08
import V1.Controls.B09
import V1.Controls.B20
import V1.Controls.B27
import V1.Controls.B40
-- wave W07 end
-- wave W08 begin
import V1.Controls.B45
import V1.Controls.B46
import V1.Controls.B108
import V1.Controls.B113
import V1.Controls.C29
import V1.Controls.C103
-- wave W08 end
-- wave W09 begin
import V1.Controls.A13
import V1.Controls.A36
import V1.Controls.A39
import V1.Controls.A69
-- wave W09 end
-- wave W10a begin
import V1.Controls.A25
import V1.Controls.B28
import V1.Controls.B88
import V1.Controls.B89
-- wave W10a end
-- wave W11 begin
-- wave W11 end
-- wave W12 begin
-- wave W12 end
-- a37 begin
import V1.Controls.A37
-- a37 end
import V1.Controls.A23
import V1.Controls.A28
import V1.Controls.A38
import V1.Controls.A41
import V1.Controls.A45
-- wave W04 begin
import V1.Controls.A82
-- wave W04 end
-- wave W02 begin
import V1.Controls.A53
import V1.Controls.A59
import V1.Controls.A76
-- wave W02 end
import V1.Controls.B22
import V1.Controls.B91
-- wave W01 begin
-- wave W01 end
import V1.Controls.E21
-- wave W03 begin
-- wave W03 end

/-!
# Every control, in one list (E1; GF-01)

One import and one entry per `V1/Controls/<ID>.lean`; `v1 control lint` checks this list against the folder, so a
control file not listed here, or listed and absent, is an error. `chain/CONTROLS.toml`, `chain/LINKS.toml`, the
engine's check registry, the required edge contracts and the required control ids are all made from this list.
-/

namespace V1.Controls

-- bz begin
def baseControls : Array Control := #[
-- bz end
  E01.control, E02.control, E03.control, E04.control, E05.control,
  E06.control, E07.control, E08.control, E09.control, E10.control,
  E11.control, E12.control, E13.control, E14.control, E15.control,
  E16.control, E17.control, E18.control, E19.control, E20.control, E22.control,
  X01.control, X02.control, X03.control, X04.control, X05.control,
  X06.control, X07.control, X08.control, X09.control, X10.control,
  P01.control, P02.control, P03.control, P04.control, P05.control,
  P06.control, P07.control, P08.control
  , A23.control
  , A28.control
  , A38.control
  , A41.control
  , A45.control
  -- wave W02 begin
  , A53.control, A59.control, A76.control
  -- wave W02 end
  -- wave W05 begin
  , B03.control, B06.control, B18.control, B19.control, B21.control, B25.control
  -- wave W05 end
  , B22.control
  , B91.control
  -- wave W01 begin
  -- wave W01 end
  , E21.control
  -- wave W03 begin
  -- wave W03 end
  -- wave W04 begin
  , A82.control
  -- wave W04 end
  -- wave W06 begin
  , B04.control, B05.control, B24.control, B95.control, C101.control
  -- wave W06 end
  -- wave W07 begin
  , B08.control, B09.control, B20.control, B27.control, B40.control
  -- wave W07 end
  -- wave W08 begin
  , B45.control, B46.control, B108.control, B113.control, C29.control, C103.control
  -- wave W08 end
  -- wave W09 begin
  , A13.control, A36.control, A39.control, A69.control
  -- wave W09 end
  -- wave W10a begin
  , A25.control, B28.control, B88.control, B89.control
  -- wave W10a end
  -- wave W11 begin
  -- wave W11 end
  -- wave W12 begin
  -- wave W12 end
  -- a37 begin
  , A37.control
  -- a37 end
]

-- bz begin
/-- Every control as its own file declares it, before the carry list is applied. -/
def rawControls : Array Control := baseControls ++ #[B37.control baseControls, BZ1.control, A66.control]

/-- Every control: `rawControls` with the carry list applied (R765.7, `V1/Carry.lean`): a listed control's release is
    `after-tag`, nothing else of it changes. -/
def allControls : Array Control := V1.Carry.apply rawControls

-- bz end
/-- The tier-lean checks of the control files (each file's `checks`, below its adapter line). A tier-file check is
    never listed here: its edge function is made from its core (hole 3). -/
def leanChecks : Array (String × V1.Chain.EdgeCheckFn) :=
  E01.checks ++ E02.checks ++ E03.checks ++ E04.checks ++ E05.checks ++
  E06.checks ++ E07.checks ++ E08.checks ++ E09.checks ++ E10.checks ++
  E11.checks ++ E12.checks ++ E14.checks ++ E16.checks ++
  X01.checks ++ X02.checks ++ X05.checks ++ X10.checks
  -- wave W01 begin
  ++ E19.checks ++ E20.checks
  -- bz begin
  ++ E18.checks ++ A66.checks
  -- bz end
  -- wave W01 end
  -- wave W09 begin
  ++ #[A13.checks[0]!, A36.checks[0]!]
  -- wave W09 end

/-- Every check the control files register: each core's own adapter (`fileCoreAdapter`), then the tier-lean checks.
    Nothing else can bind a check name (hole 3); `registryLint` refuses a name bound twice. -/
def allChecks : Array (String × V1.Chain.EdgeCheckFn) :=
  (allControls.foldl (fun acc c => acc ++ c.cores.map (fun (n, fc) => (n, fileCoreAdapter fc))) #[]) ++ leanChecks

/-- Edges of the map that no control owns yet (INTERFACE part 5; R603, R604). Status `missing` only.
    (`heath_transcription` moved to `V1/Controls/E21.lean`, I0 step 02; `figures_check` left the map with A-41,
    R603.4, I0 step 03; `axioms_doc_check`, A-36's second route (R603.5), moved to `V1/Controls/A36.lean` with
    wave W09, I0 step 16: every edge of the map is now owned.)
    Notes are FIX5's, unchanged (E1 changes no map text). -/
def unownedEdges : Array EdgeDecl := #[]

/-- Empty after E1: every owned edge lives in its control's file under `V1/Controls/<ID>.lean`. -/
def notMovedEdges : Array EdgeDecl := #[]

/-- False once E1 is complete: `registryLint` refuses any non-empty `notMovedEdges`. -/
def notMovedAllowed : Bool := false

end V1.Controls
