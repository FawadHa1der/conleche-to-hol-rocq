/- Uncompiled semantic source fragment. No IO, file decoder, environment lookup,
   supplier callback, process observation, compiler action or output action.
   It is designed to project a typed Lean.ModuleData value. The value can be
   caller-constructed; tying it to a retained decoder result and original
   file bytes remains an external, unsatisfied authentication obligation. -/
namespace ConLeche.NativeExplicitAuditV1.ModuleDataHeader

/-- All four fields of an actual Lean.Import, without stringifying its _root_.Lean.Name. -/
structure ImportView where
  module : _root_.Lean.Name
  importAll : Bool
  isExported : Bool
  isMeta : Bool

def projectImport (value : _root_.Lean.Import) : ImportView :=
  ⟨value.module, value.importAll, value.isExported, value.isMeta⟩

def restoreImport (value : ImportView) : _root_.Lean.Import :=
  { module := value.module, importAll := value.importAll,
    isExported := value.isExported, isMeta := value.isMeta }

theorem restore_project_import (value : _root_.Lean.Import) :
    restoreImport (projectImport value) = value := by
  cases value
  rfl

theorem project_restore_import (value : ImportView) :
    projectImport (restoreImport value) = value := by
  cases value
  rfl

theorem project_import_injective (left right : _root_.Lean.Import)
    (same : projectImport left = projectImport right) : left = right := by
  have recovered := congrArg restoreImport same
  simpa only [restore_project_import] using recovered

theorem projected_module (value : _root_.Lean.Import) :
    (projectImport value).module = value.module := rfl
theorem projected_import_all (value : _root_.Lean.Import) :
    (projectImport value).importAll = value.importAll := rfl
theorem projected_export (value : _root_.Lean.Import) :
    (projectImport value).isExported = value.isExported := rfl
theorem projected_meta (value : _root_.Lean.Import) :
    (projectImport value).isMeta = value.isMeta := rfl

def projectImports : List _root_.Lean.Import → List ImportView
  | [] => []
  | value :: rest => projectImport value :: projectImports rest

def restoreImports : List ImportView → List _root_.Lean.Import
  | [] => []
  | value :: rest => restoreImport value :: restoreImports rest

theorem restore_project_imports (values : List _root_.Lean.Import) :
    restoreImports (projectImports values) = values := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
    change restoreImport (projectImport value) :: restoreImports (projectImports rest) = value :: rest
    rw [restore_project_import, ih]

theorem project_imports_injective (left right : List _root_.Lean.Import)
    (same : projectImports left = projectImports right) : left = right := by
  have recovered := congrArg restoreImports same
  simpa only [restore_project_imports] using recovered

theorem projected_length (values : List _root_.Lean.Import) :
    (projectImports values).length = values.length := by
  induction values with
  | nil => rfl
  | cons value rest ih => exact congrArg Nat.succ ih

theorem projected_append (left right : List _root_.Lean.Import) :
    projectImports (left ++ right) = projectImports left ++ projectImports right := by
  induction left with
  | nil => rfl
  | cons value rest ih =>
    change projectImport value :: projectImports (rest ++ right) =
      projectImport value :: (projectImports rest ++ projectImports right)
    rw [ih]

theorem repeated_occurrences_preserved (value : _root_.Lean.Import) :
    projectImports [value, value] = [projectImport value, projectImport value] := rfl

/-- Header fields only; constants and extension entries are deliberately not projected. -/
structure HeaderView where
  isModule : Bool
  imports : List ImportView

def project (value : _root_.Lean.ModuleData) : HeaderView :=
  ⟨value.isModule, projectImports value.imports.toList⟩

theorem projected_module_status (value : _root_.Lean.ModuleData) :
    (project value).isModule = value.isModule := rfl

theorem restored_header_imports (value : _root_.Lean.ModuleData) :
    restoreImports (project value).imports = value.imports.toList :=
  restore_project_imports value.imports.toList

/-- Equality of projected headers preserves the complete ordered raw import lists. -/
theorem same_header_implies_same_imports (left right : _root_.Lean.ModuleData)
    (same : project left = project right) : left.imports.toList = right.imports.toList := by
  have importsSame := congrArg HeaderView.imports same
  exact project_imports_injective left.imports.toList right.imports.toList importsSame

theorem same_header_implies_same_status (left right : _root_.Lean.ModuleData)
    (same : project left = project right) : left.isModule = right.isModule :=
  congrArg HeaderView.isModule same

/-- JSON is restricted to the already reviewed E7 provider-plan name route. -/
private def validComponent (part : String) : Bool :=
  decide (0 < part.utf8ByteSize) && decide (part.utf8ByteSize ≤ 255) &&
  part.foldl (fun valid ch =>
    let n := ch.toNat
    valid && n != 0 && n != 46 && n != 47 && n != 92) true

private def modulePartsAux : _root_.Lean.Name → Nat → List String → Except String (List String)
  | .anonymous, _, parts =>
    if parts.isEmpty then .error "anonymous module name" else .ok parts
  | .num _ _, _, _ => .error "numeric module name component"
  | .str prefix part, remaining, parts =>
    match remaining with
    | 0 => .error "module name exceeds 128 components"
    | fuel + 1 =>
      if validComponent part then modulePartsAux prefix fuel (part :: parts)
      else .error "invalid module name component"

def moduleParts (name : _root_.Lean.Name) : Except String (List String) :=
  modulePartsAux name 128 []

def importJson (value : ImportView) : Except String _root_.Lean.Json := do
  let parts ← moduleParts value.module
  return _root_.Lean.Json.mkObj [
    ("module", .arr (parts.map _root_.Lean.Json.str).toArray),
    ("isExported", .bool value.isExported),
    ("isMeta", .bool value.isMeta),
    ("importAll", .bool value.importAll)]

private def importsJson : List ImportView → Except String (List _root_.Lean.Json)
  | [] => .ok []
  | value :: rest => do
    let first ← importJson value
    let tail ← importsJson rest
    return first :: tail

def headerJson (value : HeaderView) : Except String _root_.Lean.Json := do
  if value.imports.length > 16384 then
    .error "module header exceeds 16384 import occurrences"
  else
    let imports ← importsJson value.imports
    return _root_.Lean.Json.mkObj [
      ("isModule", .bool value.isModule),
      ("imports", .arr imports.toArray)]

/-- Supplier-facing semantic adapter: there is no separately supplied header argument. -/
def fromModuleData (value : _root_.Lean.ModuleData) : Except String _root_.Lean.Json :=
  headerJson (project value)

theorem from_module_data_is_projection (value : _root_.Lean.ModuleData) :
    fromModuleData value = headerJson (project value) := rfl

/-- Part order and multiplicity remain exactly the decoder's ordered result. -/
def projectParts : List _root_.Lean.ModuleData → List HeaderView
  | [] => []
  | value :: rest => project value :: projectParts rest

theorem projected_parts_length (values : List _root_.Lean.ModuleData) :
    (projectParts values).length = values.length := by
  induction values with
  | nil => rfl
  | cons value rest ih => exact congrArg Nat.succ ih

theorem projected_three_olean_parts (exported server privatePart : _root_.Lean.ModuleData) :
    projectParts [exported, server, privatePart] =
      [project exported, project server, project privatePart] := rfl

theorem projected_two_ir_parts (signature ir : _root_.Lean.ModuleData) :
    projectParts [signature, ir] = [project signature, project ir] := rfl

end ConLeche.NativeExplicitAuditV1.ModuleDataHeader
