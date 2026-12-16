(** Both fstat and malloc are external services. This relation requires
    a pre-RET state for each exact request, not a modeled read or buffer.
    The allocator may return NULL. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Memory X64ExecutionBound X64PrintGuard
  X64ELFMapping X64OutputSteps X64MainTest32 X64MainMapRoute X64MainReadRequest
  X64MainReadFallback X64MainReadSize X64MainReadMalloc X64MainReadNop
  X64MainReadStart X64MainReadEntry AguaLPhysicalLayout.
Import X64Words X64 X64Memory X64ExecutionBound X64PrintGuard X64ELFMapping X64OutputSteps
  X64MainTest32 X64MainMapRoute X64MainReadRequest X64MainReadFallback X64MainReadSize
  X64MainReadMalloc X64MainReadNop X64MainReadStart X64MainReadEntry AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainReadChain.

Definition ReadFile f :=
  FileAt f 1494402 fallbackText /\ FileAt f 1494420 sizeText /\
  FileAt f 1494458 startText /\ FileAt f 1494496 readText.

Definition Service := state -> state -> Prop.

Definition Reports (report : Service) f b sp jobs path desc :=
  forall req, SecondRequest f b sp jobs path desc req ->
  exists stop p, report (State req (site b 2633328)) (State stop p) /\
    BufferFrame b sp req stop p /\
    exists x, load 8 (dmem stop) (address (sp+240)) = Some x.

Definition AllocatesBuffer (alloc : Service) f b sp jobs path desc :=
  forall cap req, MallocRequest f b sp jobs path desc cap req ->
  exists stop p, alloc (State req (site b 2633376)) (State stop p) /\
    MallocFrame b sp req stop p.

Local Opaque W U store load readExecute.

Theorem fallback_to_read report alloc f b sp jobs path desc m d bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  ReadFile f -> Fallback f b sp jobs path desc m d ->
  Reports report f b sp jobs path desc -> AllocatesBuffer alloc f b sp jobs path desc ->
  let rest := skip (skip bits) in
  exists stat reply p size req stop q,
    drive readExecute 4 (State d (site b 1498498)) bits =
      Some (State stat (site b 2633328),bits) /\
    SecondRequest f b sp jobs path desc stat /\
    dmem stat = store 8 m (address sp) (U (site b 1498516)) /\
    report (State stat (site b 2633328)) (State reply p) /\
    BufferFrame b sp stat reply p /\
    load 8 (dmem reply) (address (sp+240)) = Some (U size) /\
    drive readExecute 10 (State reply p) bits =
      Some (State req (site b 2633376),rest) /\
    MallocRequest f b sp jobs path desc (wanted (low reply RAX) size) req /\
    dmem req = store 8 (dmem reply) (address sp) (U (site b 1498554)) /\
    alloc (State req (site b 2633376)) (State stop q) /\
    MallocFrame b sp req stop q /\
    (regs stop RAX = W 0 ->
      exists out, drive readExecute 3 (State stop q) rest =
        Some (State out (site b 1499633),skip rest) /\
        regs out RBX = path /\ dmem out = dmem stop) /\
    (regs stop RAX <> W 0 ->
      exists out, drive readExecute 14 (State stop q) rest =
        Some (State out (site b 2633392),skip (skip rest)) /\
        FirstRead f b sp jobs path desc (wanted (low reply RAX) size) (regs stop RAX) out /\
        dmem out = store 8 (dmem stop) (address sp) (U (site b 1498609))).
Proof.
  intros Low Above Top (FallbackCode & SizeCode & StartCode & ReadCode)
    Input Stat Allocate rest.
  destruct (fallback_request f b sp jobs path desc m d bits Low Above Top FallbackCode Input)
    as (stat & Send & StatArgs & Write1).
  destruct (Stat stat StatArgs) as (reply & p & Report & Frame & Field).
  destruct (second_return f b sp jobs path desc stat reply p bits Low Above Top SizeCode
    StatArgs Frame Field) as (size & req & Read & Malloc & Request & Write2).
  destruct (Allocate _ req Request) as (stop & q & Alloc & Returned).
  exists stat,reply,p,size,req,stop,q.
  split; [exact (lift_close _ _ _ _ Send)|]. split; [exact StatArgs|].
  split; [exact Write1|]. split; [exact Report|]. split; [exact Frame|]. split; [exact Read|].
  split; [exact (lift_close _ _ _ _ Malloc)|]. split; [exact Request|]. split; [exact Write2|].
  split; [exact Alloc|]. split; [exact Returned|].
  exact (malloc_return f b sp jobs path desc _ req stop q rest
    Low Above Top StartCode ReadCode Request Returned).
Qed.

End X64MainReadChain.
Print Assumptions X64MainReadChain.fallback_to_read.
