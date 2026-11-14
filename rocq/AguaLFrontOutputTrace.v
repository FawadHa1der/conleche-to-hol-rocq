(** A computed trace of the bytes emitted by successful real string-loop
    operations.  Memory updates and checked control remain the existing
    executable model; this trace only records their output word sequence. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLFrontUtf8Model
  AguaLFrontEscapeModel AguaLFrontEscapeCursor AguaLFrontEscapeRun AguaLFrontPlainWords AguaLFrontEscapeCheckedModel.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLFrontUtf8Model AguaLFrontEscapeModel
  AguaLFrontEscapeCursor AguaLFrontEscapeRun AguaLFrontPlainWords AguaLFrontEscapeCheckedModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontOutputTrace.
Definition escapeTailOutput m ending index : option(list word) :=
  if U index<?U ending then match escapeOneModel m ending index with
    | [ok;cp;next]=>Some(utf8Words cp)
    | _=>None end else Some[].
Definition escapeStepOutput m classes top ending index count :=
  option_map(fun suffix=>escapeRunWords m classes ending index++suffix)
    (escapeTailOutput(escapeRunMemory m classes(poolTier top)(poolIndex top)ending index count)
      ending(escapeScan m classes ending index)).
Fixpoint escapeLoopOutput fuel m classes top ending index count := match fuel with
  | O=>None
  | Datatypes.S fuel=>if U index<?U ending then
    match escapeCheckedStep m classes top(poolTier top)(poolIndex top)ending index count,
      escapeStepOutput m classes top ending index count with
    | Some cursor,Some first=>option_map(fun rest=>first++rest)
      (escapeLoopOutput fuel(escapeMemory cursor)classes top ending(escapeIndex cursor)(escapeCount cursor))
    | _,_=>None end
    else Some[]
  end.
End AguaLFrontOutputTrace.
