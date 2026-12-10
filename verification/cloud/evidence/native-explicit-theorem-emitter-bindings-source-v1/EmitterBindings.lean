/- SOURCE IMPLEMENTATION CANDIDATE ONLY; never compiled or invoked here.
   This fragment is appended under the unchanged eleven-import alias frame.
   These values are externally supplied bindings, not observed source identity. -/
namespace ConLeche.NativeExplicitAuditV1.EmitterBindings

private inductive Field where
  | nonce | candidate | emitter | runContract | sourceAuthority | toolAuthority
  | compiledObligations

private def envName : Field → String
  | .nonce => "CONLECHE_AUDIT_NONCE"
  | .candidate => "CONLECHE_AUDIT_CANDIDATE_SHA256"
  | .emitter => "CONLECHE_AUDIT_EMITTER_SHA256"
  | .runContract => "CONLECHE_AUDIT_RUN_CONTRACT_SHA256"
  | .sourceAuthority => "CONLECHE_AUDIT_SOURCE_AUTHORITY_SHA256"
  | .toolAuthority => "CONLECHE_AUDIT_TOOL_AUTHORITY_SHA256"
  | .compiledObligations => "CONLECHE_AUDIT_COMPILED_OBLIGATIONS_SHA256"

def validHex64 (s : String) : Bool :=
  s.utf8ByteSize == 64 && s.foldl (fun valid ch =>
    let n := ch.toNat
    valid && ((decide (48 ≤ n) && decide (n ≤ 57)) ||
              (decide (97 ≤ n) && decide (n ≤ 102)))) true

structure Values where
  nonce : String
  candidateSha256 : String
  emitterSha256 : String
  runContractSha256 : String
  sourceAuthoritySha256 : String
  toolAuthoritySha256 : String
  compiledObligationsSha256 : String

private def readField (field : Field) : IO String := do
  let variable := envName field
  let some value ← IO.getEnv variable
    | throw <| IO.userError ("Missing required native audit binding: " ++ variable)
  unless validHex64 value do
    throw <| IO.userError ("Invalid native audit binding (expected 64 lowercase ASCII hex bytes): " ++ variable)
  return value

def readValues : IO Values := do
  let nonce ← readField .nonce
  let candidateSha256 ← readField .candidate
  let emitterSha256 ← readField .emitter
  let runContractSha256 ← readField .runContract
  let sourceAuthoritySha256 ← readField .sourceAuthority
  let toolAuthoritySha256 ← readField .toolAuthority
  let compiledObligationsSha256 ← readField .compiledObligations
  return { nonce, candidateSha256, emitterSha256, runContractSha256,
           sourceAuthoritySha256, toolAuthoritySha256, compiledObligationsSha256 }

def authorities (v : Values) : Lean.Json :=
  .arr #[
    Lean.Json.mkObj [
      ("id", .str "source-authority-manifest"),
      ("kind", .str "source-manifest"),
      ("sha256", .str v.sourceAuthoritySha256)],
    Lean.Json.mkObj [
      ("id", .str "tool-provider-authority-manifest"),
      ("kind", .str "tool-provider-manifest"),
      ("sha256", .str v.toolAuthoritySha256)]
  ]

end ConLeche.NativeExplicitAuditV1.EmitterBindings
