(** Any successful invocation supplies the positive source fuel needed by
    the exact list append theorem; callers need no extra fuel-shape oracle. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkPushExecution.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkPushExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveWorkPushAny.
Theorem work_push_success p fuel name allocate array s value returned final:
 lookup p name=Some(exactWorkPush array allocate)->lookup p allocate=Some(exactWorkAlloc array)->
 WorkReady(heap s)array->invoke p(exec p fuel)name[value]s=Ok(returned,final)->
 locals final=locals s/\exists base,returned=[base]/\U base=U(readWord(heap s)(tier0 array)(W 0))+1/\
 U(readWord(heap final)(tier0 array)(W 0))=U base/\readWord(heap final)(tier0 array)base=value/\
 WorkReady(heap final)array/\WordStoreFrame[array](heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)array(readWord(heap s)(tier0 array)(W 0)).
Proof.
 intros Code Alloc Ready Run;destruct fuel as[|fuel].
 - unfold invoke in Run;rewrite Code in Run;discriminate.
 - exact(work_push_execution p fuel name allocate array s value returned final Code Alloc Ready Run).
Qed.
End AguaLFrontInductiveWorkPushAny.
Print Assumptions AguaLFrontInductiveWorkPushAny.work_push_success.
