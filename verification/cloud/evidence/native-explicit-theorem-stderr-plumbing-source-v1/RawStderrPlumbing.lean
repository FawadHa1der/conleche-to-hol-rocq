/- UNCOMPILED, UNINVOKED TRANSPORT PLUMBING ONLY.
   The semantic producer is absent. Supplied data are not observations or proofs.
   Append after the unchanged alias/bindings/canonical/structural fragments. -/
namespace ConLeche.NativeExplicitAuditV1.RawStderrPlumbing
open Lean
open Lean.Elab.Command

def rawSchema : String := "native_explicit_theorem_stderr_audit_raw_v1"

/-- Input to a transport layer, not an authenticated environment observation.
    A future semantic producer must compute and independently check every field. -/
structure SuppliedSemanticRecords where
  mainModule : Name
  roots : Array Name
  checkedConstantCount : Nat
  checkedCSimpCount : Nat
  middleRecords : Array Json
  footerFields : List (String × Json)

private def hasKey (key : String) : List (String × Json) → Bool
  | [] => false
  | (other, _) :: rest => key == other || hasKey key rest

private def uniqueFields : List (String × Json) → Bool
  | [] => true
  | (key, _) :: rest => !hasKey key rest && uniqueFields rest

/-- Only transport-owned fields are constructed here. No semantic success flag
    or fabricated kernel/provider/root/graph/compiled-view row is produced. -/
def frameFooter (fields : List (String × Json)) : Except String Json := do
  let allFields := [("schema", .str rawSchema), ("kind", .str "footer")] ++ fields
  unless uniqueFields allFields do throw "Duplicate or reserved footer field"
  return Json.mkObj allFields

def frameHeader (bindings : EmitterBindings.Values) (effectiveStderrAsMessages : Bool)
    (supplied : SuppliedSemanticRecords) : Except String Json := do
  if effectiveStderrAsMessages then throw "Raw stderr requires stderrAsMessages=false"
  return Json.mkObj [
    ("schema", .str rawSchema), ("kind", .str "header"),
    ("candidateSha256", .str bindings.candidateSha256),
    ("emitterSha256", .str bindings.emitterSha256),
    ("runContractSha256", .str bindings.runContractSha256),
    ("nonce", .str bindings.nonce),
    ("roots", .arr (supplied.roots.map StructuralJson.name)),
    ("authorities", EmitterBindings.authorities bindings),
    ("mainModule", StructuralJson.name supplied.mainModule),
    ("universePolicy", .str "ordered-alpha-only"),
    ("checkedConstantCount", .str (toString supplied.checkedConstantCount)),
    ("checkedCSimpCount", .str (toString supplied.checkedCSimpCount)),
    ("auditChannel", .str "stderr"),
    ("stderrAsMessages", .bool effectiveStderrAsMessages)]

def canonicalLine (record : Json) : Except String ByteArray := do
  return ((← Codec.canonical record) ++ "\n").toUTF8

/-- Encode everything before obtaining the current stream. This catches pure
    framing/canonical failures before writes; it is not a semantic validator. -/
def prepareLines (bindings : EmitterBindings.Values) (effectiveStderrAsMessages : Bool)
    (supplied : SuppliedSemanticRecords) : Except String (Array ByteArray) := do
  let header ← frameHeader bindings effectiveStderrAsMessages supplied
  let footer ← frameFooter supplied.footerFields
  let mut lines := #[← canonicalLine header]
  for record in supplied.middleRecords do
    lines := lines.push (← canonicalLine record)
  lines := lines.push (← canonicalLine footer)
  return lines

private def checkedIO (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error message => throw <| IO.userError message

private def writePreparedLines (lines : Array ByteArray) : IO Unit := do
  let stream ← IO.getStderr
  for line in lines do
    stream.write line
  stream.flush

/-- No invocation or semantic supplier exists in this milestone. The callback
    is pure and must be supplied by a separately reviewed actual audit producer.
    The observed inner option does not authenticate the outer wrapper, thread
    stream provider, OS capture, collector, EOF, or process terminal. -/
def emitSuppliedRecords
    (build : EmitterBindings.Values → Except String SuppliedSemanticRecords) : CommandElabM Unit := do
  let effectiveStderrAsMessages := Lean.Core.stderrAsMessages.get (← getOptions)
  if effectiveStderrAsMessages then
    throwError "Raw stderr requires stderrAsMessages=false before emission"
  let bindings ← EmitterBindings.readValues
  let supplied ← checkedIO (build bindings)
  let lines ← checkedIO (prepareLines bindings effectiveStderrAsMessages supplied)
  writePreparedLines lines

end ConLeche.NativeExplicitAuditV1.RawStderrPlumbing
