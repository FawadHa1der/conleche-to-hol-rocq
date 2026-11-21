(** Successful actual declaration append identifies all nine physical writes
    and its real count/capacity guards, restoring the caller's complete locals. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontDeclPushCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontDeclPushCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclPushExecution.
Local Opaque U W word byte add mul len64 ld64 set64 bound.
Theorem decl_push_success p fuel name s kind n paramsStart paramsCount ty value hint height returned final:
 lookup p name=Some exactDeclPush->
 invoke p(exec p fuel)name[kind;n;paramsStart;paramsCount;ty;value;hint;height]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\exists count,
 ld64(heap s)(tier0 67)(W 0)=Ok count /\U(len64(heap s)(tier0 67))<>0 /\U count<1152921504606846976 /\
 U(add(declRowBase count)(W 8))<=U(len64(heap s)(tier0 67)) /\
 heap final=declPushMemory(heap s)count kind n paramsStart paramsCount ty value hint height.
Proof.
 intros Lookup Run;destruct fuel as[|fuel];[unfold invoke in Run;rewrite Lookup in Run;discriminate|].
 unfold invoke in Run;rewrite Lookup in Run;cbn[exactDeclPush body exec declPushBody step evalC evalE evalCmp evalArgs bind locals localsInit nth heap setLoc setHeap Nat.eqb]in Run.
 unfold X64Words.eqb in Run;change(U(W 0))with 0 in Run;change(U(W 1152921504606846976))with 1152921504606846976 in Run.
 destruct(U(len64(heap s)(tier0 67))=?0)eqn:Nonempty;cbn[bind heap locals setLoc localsInit nth Nat.eqb]in Run;[discriminate|].
 destruct(ld64(heap s)(tier0 67)(W 0))as[count|error]eqn:Count;cbn[bind setLoc locals heap Nat.eqb]in Run;[|discriminate].
 destruct(1152921504606846976<=?U count)eqn:Small;cbn[bind heap locals setLoc localsInit nth Nat.eqb]in Run;[discriminate|].
 change(evalBin BMul count(W 8))with(mul count(W 8))in Run.
 change(evalBin BAdd(W 1)(mul count(W 8)))with(declRowBase count)in Run.
 change(evalBin BAdd(declRowBase count)(W 8))with(add(declRowBase count)(W 8))in Run.
 destruct(U(len64(heap s)(tier0 67))<?U(add(declRowBase count)(W 8)))eqn:Room;cbn[bind heap locals setLoc localsInit nth Nat.eqb]in Run;[discriminate|].
 repeat match type of Run with
 |context[evalBin BAdd ?x ?y]=>change(evalBin BAdd x y)with(add x y)in Run
 |context[if ?test then _ else _]=>destruct test eqn:?;cbn[bind setHeap heap locals setLoc Nat.eqb]in Run;try discriminate end.
 injection Run as Returned Final;subst returned final;split;[reflexivity|split;[reflexivity|exists count]].
 split;[reflexivity|split;[apply Z.eqb_neq;exact Nonempty|split;[apply Z.leb_gt;exact Small|split;[apply Z.ltb_ge;exact Room|reflexivity]]]].
Qed.
End AguaLFrontDeclPushExecution.
Print Assumptions AguaLFrontDeclPushExecution.decl_push_success.
