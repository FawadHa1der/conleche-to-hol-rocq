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
