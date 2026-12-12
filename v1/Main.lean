import V1
import V1.ReadsEmit
import V1.WholebookCollect
-- render begin
import V1.Render
-- render end
-- release begin
import V1.Release
-- release end

open V1

-- restamp begin
private def usageText : String :=
  -- render begin
  -- namewrite begin
  -- record begin
  -- release begin
  "usage: v1 <prove|agree|score|cut|scan|reads|tag|chain|control|restamp|record|render|signoff|wholebook|release> [ARGS...]"
  -- release end
  -- record end
  -- namewrite end
  -- render end
-- restamp end

def main (args : List String) : IO UInt32 := do
  -- exit-on-panic begin (I1 step 33: set here for the v1 process, not by the library calls a test worker makes in-process)
  V1.Views.setExitOnPanic true
  -- exit-on-panic end
  let cmdLabel := match args with
    | cmd :: _ => if cmd.startsWith "-" then "cli" else cmd
    | [] => "help"
  try
    match args with
    | [] | ["--help"] | ["-h"] =>
      printSummary "help" .badInput usageText
    | "prove" :: rest => runProve rest
    | "agree" :: rest => runAgree rest
    | "score" :: rest => runScore rest
    | "wholebook" :: rest => V1.WholebookCollect.run rest
    | "cut" :: rest => runCut rest
    | "scan" :: rest => runScan rest
    | "reads" :: rest => runReadsWithEmit rest
    -- tagwrite begin
    | "tag" :: rest => if rest.contains "--create" then V1.Tag.runCreateTag rest else runTag rest
    -- tagwrite end
    | "chain" :: rest => V1.Chain.runChain rest
    | "control" :: rest => V1.Controls.runControl rest
    -- release begin
    | "release" :: rest => V1.Release.runRelease rest
    -- release end
    -- namewrite begin
    | "signoff" :: rest => V1.Signoff.runSignoff rest
    -- namewrite end
    -- restamp begin
    | "restamp" :: rest => V1.Restamp.runRestamp rest
    -- restamp end
    -- record begin
    | "record" :: rest => V1.Record.runRecord rest
    -- record end
    -- render begin
    | "render" :: rest => V1.Render.run rest
    -- render end
    | cmd :: _ => printSummary "cli" .badInput s!"unknown subcommand '{cmd}'; {usageText}"
  catch e =>
    printSummary cmdLabel .badInput s!"IO error: {e}"
