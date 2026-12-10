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
