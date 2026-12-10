/- Uncompiled semantic source fragment. No IO, file decoder, environment lookup,
   supplier callback, process observation, compiler action or output action.
   It projects the typed ModuleData returned by the retained Lean decoder;
   authentication of that decoder and its original bytes remains external. -/
namespace ConLeche.NativeExplicitAuditV1.ModuleDataHeader
open Lean

/-- All four fields of an actual Lean.Import, without stringifying its Name. -/
structure ImportView where
  module : Name
  importAll : Bool
  isExported : Bool
  isMeta : Bool

def projectImport (value : Import) : ImportView :=
  ⟨value.module, value.importAll, value.isExported, value.isMeta⟩

def restoreImport (value : ImportView) : Import :=
  { module := value.module, importAll := value.importAll,
    isExported := value.isExported, isMeta := value.isMeta }

theorem restore_project_import (value : Import) :
    restoreImport (projectImport value) = value := by
  cases value
  rfl

theorem project_restore_import (value : ImportView) :
    projectImport (restoreImport value) = value := by
  cases value
  rfl

theorem project_import_injective (left right : Import)
    (same : projectImport left = projectImport right) : left = right := by
  have recovered := congrArg restoreImport same
  simpa only [restore_project_import] using recovered

theorem projected_module (value : Import) :
    (projectImport value).module = value.module := rfl
theorem projected_import_all (value : Import) :
    (projectImport value).importAll = value.importAll := rfl
theorem projected_export (value : Import) :
    (projectImport value).isExported = value.isExported := rfl
theorem projected_meta (value : Import) :
    (projectImport value).isMeta = value.isMeta := rfl

def projectImports : List Import → List ImportView
  | [] => []
  | value :: rest => projectImport value :: projectImports rest

def restoreImports : List ImportView → List Import
  | [] => []
  | value :: rest => restoreImport value :: restoreImports rest

theorem restore_project_imports (values : List Import) :
    restoreImports (projectImports values) = values := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
    change restoreImport (projectImport value) :: restoreImports (projectImports rest) = value :: rest
    rw [restore_project_import, ih]

theorem project_imports_injective (left right : List Import)
    (same : projectImports left = projectImports right) : left = right := by
  have recovered := congrArg restoreImports same
  simpa only [restore_project_imports] using recovered

theorem projected_length (values : List Import) :
    (projectImports values).length = values.length := by
  induction values with
  | nil => rfl
  | cons value rest ih => exact congrArg Nat.succ ih

theorem projected_append (left right : List Import) :
    projectImports (left ++ right) = projectImports left ++ projectImports right := by
  induction left with
  | nil => rfl
  | cons value rest ih =>
    change projectImport value :: projectImports (rest ++ right) =
      projectImport value :: (projectImports rest ++ projectImports right)
    rw [ih]

theorem repeated_occurrences_preserved (value : Import) :
    projectImports [value, value] = [projectImport value, projectImport value] := rfl

/-- Header fields only; constants and extension entries are deliberately not projected. -/
structure HeaderView where
  isModule : Bool
  imports : List ImportView

def project (value : ModuleData) : HeaderView :=
  ⟨value.isModule, projectImports value.imports.toList⟩

theorem projected_module_status (value : ModuleData) :
    (project value).isModule = value.isModule := rfl

theorem restored_header_imports (value : ModuleData) :
    restoreImports (project value).imports = value.imports.toList :=
  restore_project_imports value.imports.toList

/-- Equality of projected headers preserves the complete ordered raw import lists. -/
theorem same_header_implies_same_imports (left right : ModuleData)
    (same : project left = project right) : left.imports.toList = right.imports.toList := by
  have importsSame := congrArg HeaderView.imports same
  exact project_imports_injective left.imports.toList right.imports.toList importsSame

theorem same_header_implies_same_status (left right : ModuleData)
    (same : project left = project right) : left.isModule = right.isModule :=
  congrArg HeaderView.isModule same

/-- JSON is restricted to the already reviewed E7 provider-plan name route. -/
private def validComponent (part : String) : Bool :=
  decide (0 < part.utf8ByteSize) && decide (part.utf8ByteSize ≤ 255) &&
  part.foldl (fun valid ch =>
    let n := ch.toNat
    valid && n != 0 && n != 46 && n != 47 && n != 92) true

private def modulePartsAux : Name → Nat → List String → Except String (List String)
  | .anonymous, _, parts =>
    if parts.isEmpty then .error "anonymous module name" else .ok parts
  | .num _ _, _, _ => .error "numeric module name component"
  | .str prefix part, remaining, parts =>
    match remaining with
    | 0 => .error "module name exceeds 128 components"
    | fuel + 1 =>
      if validComponent part then modulePartsAux prefix fuel (part :: parts)
      else .error "invalid module name component"

def moduleParts (name : Name) : Except String (List String) :=
  modulePartsAux name 128 []

def importJson (value : ImportView) : Except String Json := do
  let parts ← moduleParts value.module
  return Json.mkObj [
    ("module", .arr (parts.map Json.str).toArray),
    ("isExported", .bool value.isExported),
    ("isMeta", .bool value.isMeta),
    ("importAll", .bool value.importAll)]

private def importsJson : List ImportView → Except String (List Json)
  | [] => .ok []
  | value :: rest => do
    let first ← importJson value
    let tail ← importsJson rest
    return first :: tail

def headerJson (value : HeaderView) : Except String Json := do
  if value.imports.length > 16384 then
    .error "module header exceeds 16384 import occurrences"
  else
    let imports ← importsJson value.imports
    return Json.mkObj [
      ("isModule", .bool value.isModule),
      ("imports", .arr imports.toArray)]

/-- Supplier-facing semantic adapter: there is no separately supplied header argument. -/
def fromModuleData (value : ModuleData) : Except String Json :=
  headerJson (project value)

theorem from_module_data_is_projection (value : ModuleData) :
    fromModuleData value = headerJson (project value) := rfl

/-- Part order and multiplicity remain exactly the decoder's ordered result. -/
def projectParts : List ModuleData → List HeaderView
  | [] => []
  | value :: rest => project value :: projectParts rest

theorem projected_parts_length (values : List ModuleData) :
    (projectParts values).length = values.length := by
  induction values with
  | nil => rfl
  | cons value rest ih => exact congrArg Nat.succ ih

theorem projected_three_olean_parts (exported server privatePart : ModuleData) :
    projectParts [exported, server, privatePart] =
      [project exported, project server, project privatePart] := rfl

theorem projected_two_ir_parts (signature ir : ModuleData) :
    projectParts [signature, ir] = [project signature, project ir] := rfl

end ConLeche.NativeExplicitAuditV1.ModuleDataHeader
