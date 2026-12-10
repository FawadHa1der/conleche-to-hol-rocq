/- SOURCE CANDIDATE ONLY: never compiled or executed in this source-spec task.
   Deliberately no `module` header: the audit requires full private imports.
   This file fixes the independent statements and the audit's direct import frame.
   It does not implement the structural emitter or report audit success. -/
import ConLeche.MainTheorem
import Lean.Elab.Command
import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.CSimpAttr
import Lean.Elab.ComputedFields
import Lean.Data.Json.Basic
import Lean.Data.Json.Printer

namespace ConLeche.NativeExplicitAuditV1
open ConLeche.SetTheory
open ConLeche.Cached (checkDecls)
universe w

theorem model_exists_checked (V : Type w) [inst : SetTheory V]
    (pins : List NatOpPinSet) (ds : Array Declaration) (env : Env)
    (accepted : checkDecls .verified pins ds = .ok env) :
    Nonempty (Model V env) :=
  @ConLeche.model_exists.{w} V inst pins ds env accepted

open ConLeche.Frontend in
theorem no_False_declaration_checked (V : Type w) [inst : SetTheory V]
    (pins : List NatOpPinSet) (chunks : List ByteArray)
    (h : jsonWithTheoremFalse chunks) :
    ∃ e, (do
      let pre ← builtinPreludeE
      let r ← parseChunks chunks
      let ds := preparePrelude pre r.decls
      checkDecls .verified pins ds) = .error e :=
  @ConLeche.no_False_declaration.{w} V inst pins chunks h

end ConLeche.NativeExplicitAuditV1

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

/- Uncompiled source candidate under the unchanged eleven-import audit frame.
   No invocation, environment lookup, file IO or provider claim is present. -/
namespace ConLeche.NativeExplicitAuditV1.Codec
open Lean

private def chars (s : String) : List Char :=
  (s.foldl (fun acc ch => ch :: acc) []).reverse

private def charsLT : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: restA, b :: restB =>
    if a.toNat < b.toNat then true
    else if b.toNat < a.toNat then false
    else charsLT restA restB

private def insertField (x : String × Json) : List (String × Json) → List (String × Json)
  | [] => [x]
  | y :: ys => if charsLT (chars x.1) (chars y.1) then x :: y :: ys
                else y :: insertField x ys

private def sortFields : List (String × Json) → List (String × Json)
  | [] => []
  | x :: xs => insertField x (sortFields xs)

private def escapeChar (out : String) (ch : Char) : String :=
  let n := ch.toNat
  if n == 34 then out ++ "\\\""
  else if n == 92 then out ++ "\\\\"
  else if n == 8 then out ++ "\\b"
  else if n == 9 then out ++ "\\t"
  else if n == 10 then out ++ "\\n"
  else if n == 12 then out ++ "\\f"
  else if n == 13 then out ++ "\\r"
  else if n < 32 then
    ((out ++ "\\u00").push (Nat.digitChar (n / 16))).push (Nat.digitChar (n % 16))
  else out.push ch

def quoteString (s : String) : String :=
  (s.foldl escapeChar "\"") ++ "\""

partial def canonical : Json → Except String String
  | .null => return "null"
  | .bool true => return "true"
  | .bool false => return "false"
  | .num _ => throw "Numeric JSON is forbidden; use canonical decimal strings"
  | .str s => return quoteString s
  | .arr values => do
    let mut out := "["
    let mut separator := ""
    for value in values do
      out := out ++ separator ++ (← canonical value)
      separator := ","
    return out ++ "]"
  | .obj values => do
    let entries := sortFields (values.foldl (fun acc key value => (key, value) :: acc) [])
    let mut out := "{"
    let mut separator := ""
    for (key, value) in entries do
      out := out ++ separator ++ quoteString key ++ ":" ++ (← canonical value)
      separator := ","
    return out ++ "}"

private def initialHash : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

private def roundConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
  0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
  0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
  0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
  0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
  0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def rotr (x amount : UInt32) : UInt32 :=
  (x >>> amount) ||| (x <<< (32 - amount))

private def small0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
private def small1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)
private def large0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
private def large1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
private def choose (x y z : UInt32) : UInt32 := (x &&& y) ^^^ ((~~~x) &&& z)
private def majority (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

private def block (state : Array UInt32) (bytes : Array UInt8) : Array UInt32 := Id.run do
  let mut words : Array UInt32 := #[]
  for i in [0:16] do
    let offset := 4 * i
    let b0 := UInt32.ofNat bytes[offset]!.toNat
    let b1 := UInt32.ofNat bytes[offset + 1]!.toNat
    let b2 := UInt32.ofNat bytes[offset + 2]!.toNat
    let b3 := UInt32.ofNat bytes[offset + 3]!.toNat
    words := words.push ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
  for i in [16:64] do
    words := words.push (small1 words[i - 2]! + words[i - 7]! + small0 words[i - 15]! + words[i - 16]!)
  let mut a := state[0]!
  let mut b := state[1]!
  let mut c := state[2]!
  let mut d := state[3]!
  let mut e := state[4]!
  let mut f := state[5]!
  let mut g := state[6]!
  let mut h := state[7]!
  for i in [0:64] do
    let t1 := h + large1 e + choose e f g + roundConstants[i]! + words[i]!
    let t2 := large0 a + majority a b c
    h := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return #[state[0]! + a, state[1]! + b, state[2]! + c, state[3]! + d,
           state[4]! + e, state[5]! + f, state[6]! + g, state[7]! + h]

private def hexWord (value : UInt32) : String := Id.run do
  let mut out := ""
  for i in [0:8] do
    out := out.push (Nat.digitChar ((value.toNat / 16 ^ (7 - i)) % 16))
  return out

def sha256Bytes (input : ByteArray) : Except String String := do
  let length := input.size
  if length ≥ 2 ^ 61 then throw "SHA-256 input bit length exceeds 64-bit field"
  let mut padded := input.data.push 128
  let zeros := (56 + 64 - ((length + 1) % 64)) % 64
  for _ in [0:zeros] do padded := padded.push 0
  for i in [0:8] do
    padded := padded.push (UInt8.ofNat (((length * 8) / 2 ^ (8 * (7 - i))) % 256))
  let mut state := initialHash
  for i in [0:padded.size / 64] do
    state := block state (padded.extract (64 * i) (64 * i + 64))
  let mut out := ""
  for word in state do out := out ++ hexWord word
  return out

def sha256String (input : String) : Except String String := sha256Bytes input.toUTF8

def canonicalSha256 (value : Json) : Except String String := do
  sha256String (← canonical value)

end ConLeche.NativeExplicitAuditV1.Codec

/- Uncompiled source candidate under the unchanged eleven-import audit frame.
   Direct constructor traversal; no foldConsts, pointer/hash cache, pretty Expr
   printing, environment observation, kernel invocation, or output action. -/
namespace ConLeche.NativeExplicitAuditV1.StructuralJson
open Lean

private def tag (name : String) (fields : Array Json := #[]) : Json :=
  .arr (#[.str name] ++ fields)

private def nat (value : Nat) : Json := .str (toString value)
private def int (value : Int) : Json := .str (toString value)

def name : Name → Json
  | .anonymous => tag "anonymous"
  | .str prefix part => tag "str" #[name prefix, .str part]
  | .num prefix part => tag "num" #[name prefix, nat part]

private def names (values : List Name) : Json := .arr (values.map name).toArray

def level : Level → Json
  | .zero => tag "zero"
  | .succ value => tag "succ" #[level value]
  | .max left right => tag "max" #[level left, level right]
  | .imax left right => tag "imax" #[level left, level right]
  | .param value => tag "param" #[name value]
  | .mvar value => tag "mvar" #[name value.name]

private def levels (values : List Level) : Json := .arr (values.map level).toArray

def binderInfo : BinderInfo → Json
  | .default => .str "default"
  | .implicit => .str "implicit"
  | .strictImplicit => .str "strictImplicit"
  | .instImplicit => .str "instImplicit"

def literal : Literal → Json
  | .natVal value => tag "natVal" #[nat value]
  | .strVal value => tag "strVal" #[.str value]

def substring (value : Substring.Raw) : Json := Json.mkObj [
  ("str", .str value.str), ("startPos", nat value.startPos.byteIdx),
  ("stopPos", nat value.stopPos.byteIdx)]

def sourceInfo : SourceInfo → Json
  | .none => tag "none"
  | .original leading position trailing endPosition =>
    tag "original" #[substring leading, nat position.byteIdx, substring trailing, nat endPosition.byteIdx]
  | .synthetic position endPosition canonical =>
    tag "synthetic" #[nat position.byteIdx, nat endPosition.byteIdx, .bool canonical]

def preresolved : Syntax.Preresolved → Json
  | .namespace value => tag "namespace" #[name value]
  | .decl value fields => tag "decl" #[name value, .arr (fields.map Json.str).toArray]

partial def syntaxJson : Syntax → Json
  | .missing => tag "missing"
  | .node info kind arguments => tag "node" #[sourceInfo info, name kind, .arr (arguments.map syntaxJson)]
  | .atom info value => tag "atom" #[sourceInfo info, .str value]
  | .ident info rawValue value resolved =>
    tag "ident" #[sourceInfo info, substring rawValue, name value, .arr (resolved.map preresolved).toArray]

def dataValue : DataValue → Json
  | .ofString value => tag "ofString" #[.str value]
  | .ofBool value => tag "ofBool" #[.bool value]
  | .ofName value => tag "ofName" #[name value]
  | .ofNat value => tag "ofNat" #[nat value]
  | .ofInt value => tag "ofInt" #[int value]
  | .ofSyntax value => tag "ofSyntax" #[syntaxJson value]

def mdata (value : MData) : Json :=
  .arr (value.entries.map (fun (key, value) => Json.mkObj [
    ("key", name key), ("value", dataValue value)])).toArray

partial def expr : Expr → Json
  | .bvar index => tag "bvar" #[nat index]
  | .fvar id => tag "fvar" #[name id.name]
  | .mvar id => tag "mvar" #[name id.name]
  | .sort value => tag "sort" #[level value]
  | .const value universes => tag "const" #[name value, levels universes]
  | .app function argument => tag "app" #[expr function, expr argument]
  | .lam display domain body info => tag "lam" #[name display, expr domain, expr body, binderInfo info]
  | .forallE display domain body info => tag "forallE" #[name display, expr domain, expr body, binderInfo info]
  | .letE display type value body nondep => tag "letE" #[name display, expr type, expr value, expr body, .bool nondep]
  | .lit value => tag "lit" #[literal value]
  | .mdata data value => tag "mdata" #[mdata data, expr value]
  | .proj typeName index value => tag "proj" #[name typeName, nat index, expr value]

def reducibility : ReducibilityHints → Json
  | .opaque => tag "opaque"
  | .abbrev => tag "abbrev"
  | .regular height => tag "regular" #[nat height.toNat]

def definitionSafety : DefinitionSafety → Json
  | .unsafe => .str "unsafe"
  | .safe => .str "safe"
  | .partial => .str "partial"

def quotKind : QuotKind → Json
  | .type => .str "type"
  | .ctor => .str "ctor"
  | .lift => .str "lift"
  | .ind => .str "ind"

private def common (value : ConstantVal) : List (String × Json) := [
  ("name", name value.name), ("levelParams", names value.levelParams), ("type", expr value.type)]

private def recursorRule (value : RecursorRule) : Json := Json.mkObj [
  ("ctor", name value.ctor), ("nfields", nat value.nfields), ("rhs", expr value.rhs)]

def constantInfo : ConstantInfo → Json
  | .axiomInfo value => tag "axiomInfo" #[Json.mkObj (common value.toConstantVal ++ [
    ("isUnsafe", .bool value.isUnsafe)])]
  | .defnInfo value => tag "defnInfo" #[Json.mkObj (common value.toConstantVal ++ [
    ("value", expr value.value), ("hints", reducibility value.hints),
    ("safety", definitionSafety value.safety), ("all", names value.all)])]
  | .thmInfo value => tag "thmInfo" #[Json.mkObj (common value.toConstantVal ++ [
    ("value", expr value.value), ("all", names value.all)])]
  | .opaqueInfo value => tag "opaqueInfo" #[Json.mkObj (common value.toConstantVal ++ [
    ("value", expr value.value), ("isUnsafe", .bool value.isUnsafe), ("all", names value.all)])]
  | .quotInfo value => tag "quotInfo" #[Json.mkObj (common value.toConstantVal ++ [
    ("kind", quotKind value.kind)])]
  | .inductInfo value => tag "inductInfo" #[Json.mkObj (common value.toConstantVal ++ [
    ("numParams", nat value.numParams), ("numIndices", nat value.numIndices),
    ("all", names value.all), ("ctors", names value.ctors), ("numNested", nat value.numNested),
    ("isRec", .bool value.isRec), ("isUnsafe", .bool value.isUnsafe), ("isReflexive", .bool value.isReflexive)])]
  | .ctorInfo value => tag "ctorInfo" #[Json.mkObj (common value.toConstantVal ++ [
    ("induct", name value.induct), ("cidx", nat value.cidx), ("numParams", nat value.numParams),
    ("numFields", nat value.numFields), ("isUnsafe", .bool value.isUnsafe)])]
  | .recInfo value => tag "recInfo" #[Json.mkObj (common value.toConstantVal ++ [
    ("all", names value.all), ("numParams", nat value.numParams), ("numIndices", nat value.numIndices),
    ("numMotives", nat value.numMotives), ("numMinors", nat value.numMinors),
    ("rules", .arr (value.rules.map recursorRule).toArray), ("k", .bool value.k), ("isUnsafe", .bool value.isUnsafe)])]

def externEntry : ExternEntry → Json
  | .adhoc backend => tag "adhoc" #[name backend]
  | .inline backend pattern => tag "inline" #[name backend, .str pattern]
  | .standard backend symbol => tag "standard" #[name backend, .str symbol]
  | .opaque => tag "opaque"

def csimpEntry (value : Lean.Compiler.CSimp.Entry) : Json := Json.mkObj [
  ("fromDeclName", name value.fromDeclName), ("toDeclName", name value.toDeclName),
  ("thmName", name value.thmName)]

def optionName : Option Name → Json
  | none => tag "none"
  | some value => tag "some" #[name value]

end ConLeche.NativeExplicitAuditV1.StructuralJson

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
