(** Exact hash and scratch-skip locals obtained from the actual source
    assignments and checked open-mode read. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaGrowHash
  AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaSortInternCode.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaGrowHash
  AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaSortInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSortInternPrepare.
Local Opaque U W evalBin eqb.
Definition sortPrepared s (on:bool) :=
  let start:=setLoc (setLoc s 1 (fnvWord (locals s 0))) 2 (W 0) in
  if on then setLoc start 2 (sortSkip (locals s 0)) else start.
Theorem sort_intern_prepare p k findName pushName pb sb s on r final :
  negb (eqb (readWord (heap s) (tier0 1) (W 1)) (W 0))=on ->
  step p k (sortInternBody findName pushName pb sb) s=Ok (r,final) ->
  step p k (sortInternTail findName pushName pb sb) (sortPrepared s on)=Ok (r,final).
Proof.
  intros Open Run.
  change (step p k (Seq (Ite wordOpen (Assign 2 sortSkipExpr) Skip) (sortInternTail findName pushName pb sb))
    (setLoc (setLoc s 1 (fnvWord (locals s 0))) 2 (W 0))=Ok (r,final)) in Run.
  set (start:=setLoc (setLoc s 1 (fnvWord (locals s 0))) 2 (W 0)) in *.
  cbn [step] in Run; destruct (evalC wordOpen start) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
  assert (On:opened=on) by (apply word_open_read with (s:=start); assumption).
  subst opened; destruct on; cbn [step evalE sortSkipExpr bind] in Run; exact Run.
Qed.
Print Assumptions sort_intern_prepare.
End AguaLArenaSortInternPrepare.
