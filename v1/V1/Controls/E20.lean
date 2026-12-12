import V1.Controls.E19

namespace V1.Controls.E20
open V1 V1.Chain V1.Controls

/-! ## Core -/
def core : CoreIn → E19.Facts → BookIUnit → IO CoreOut := E19.boundCore "astra"

def control : Control := {
  id := "E20", family := "edition", scope := "unit"
  control := "Read, family 2: CLEAR and bound to the current bytes"
  redWhen := "void, NOT CLEAR, or missing", upstream := "E01-E18", release := "v1"
  note := "Astra family; uses E19's shared answer, exception, manifest and gate checks. Routes A-51/A-58 are folded once by E19."
  edges := #[
    { id := "reads_bound_astra", fromPats := E19.gateFrom, toPat := "read:u:astra", check := "reads_bound_astra", status := .built, order := 450 },
    { id := "read_gate_astra", fromPats := E19.gateFrom, toPat := "read:u:astra", check := "read_gate_astra", status := .built, order := 460 }
  ]
  routes := #[
    { check := "reads_bound_astra", clean := "testdata/chain/E20/clean", plant := "testdata/chain/E20/plant-unbound-answer", target := "read:I.1:astra", key := "unbound_answer:astra" },
    { check := "read_gate_astra", clean := "testdata/chain/E20/clean", plant := "testdata/chain/E20/plant-not-clear", target := "read:I.1:astra", key := "not_clear:veto:B" }
  ]
  plants := #[
    { check := "reads_bound_astra", fixture := "testdata/chain/E20/plant-authority-schema", target := "read:I.1:astra", key := "input_malformed:policy/AUTHORITY.toml" },
    { check := "reads_bound_astra", fixture := "testdata/chain/E20/plant-at", target := "read:I.1:astra", key := "input_missing:--at" },
    { check := "reads_bound_astra", fixture := "testdata/chain/E20/plant-raw-missing", target := "read:I.1:astra", key := "input_missing:evidence/reads/gates/astra/I.1.answer.md" },
    { check := "reads_bound_astra", fixture := "testdata/chain/E20/plant-raw-empty", target := "read:I.1:astra", key := "input_empty:evidence/reads/gates/astra/I.1.answer.md" },
    { check := "reads_bound_astra", fixture := "testdata/chain/E20/plant-raw-unreadable", target := "read:I.1:astra", key := "input_unreadable:evidence/reads/gates/astra/I.1.answer.md" }
  ]
  inputs := E19.control.inputs
  causes := E19.allCauses
}
end V1.Controls.E20

/-! ## Adapter -/
namespace V1.Controls.E20

def checks : Array (String × V1.Chain.EdgeCheckFn) := #[
  ("reads_bound_astra", leanUnitAdapter core E19.facts),
  ("read_gate_astra", leanUnitAdapter (E19.gateCore "astra") E19.facts)
]
end V1.Controls.E20
