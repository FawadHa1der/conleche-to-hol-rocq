(** Recover the checked pool append and the actual intern_ls call from
    original checker function 1549 (str_ls1). The postcondition deliberately
    stops at the interner's entry; its graph-extension proof remains separate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
 AguaLArenaPool AguaLArenaPoolPrefix AguaLFrontIdGet AguaLStrLs1Pool
 AguaCheckerSourcePart048 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPool
 AguaLArenaPoolPrefix AguaLFrontIdGet AguaLStrLs1Pool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStrLs1Execution.
Definition ready s:=
 let top:=poolTop(heap s)in
 State(pushed(heap s)(locals s 0%nat))
  (locals(setLoc(setLoc(setLoc s 1 top)3(poolTier top))4(evalBin BShl(poolTier top)(W 40)))).
Local Opaque U W add sub invoke poolTop poolTier poolIndex.

Theorem body_pool p interpreter s signal final:
 PoolOK(heap s)->
 step p interpreter(body AguaCheckerSourceFn1549)s=Ok(signal,final)->
 exists values called,
 invoke p interpreter "intern_ls"[poolTop(heap s);W 1](ready s)=Ok(values,called) /\
 signal=Returned[hd(W 0)values] /\ heap final=heap called /\
 PoolOK(heap(ready s)) /\ PoolPrefixAgree(heap s)(heap(ready s))(poolTop(heap s)) /\
 poolRead(heap(ready s))(poolTop(heap s))=locals s 0%nat /\
 poolTop(heap(ready s))=add(poolTop(heap s))(W 1).
Proof.
 intros OK Run;cbn[AguaCheckerSourceFn1549 body step evalE evalC evalCmp evalBin bind]in Run.
 destruct(ld64(heap s)(tier0 1)(W 0))as[top|error]eqn:Top;cbn[bind]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ Top)as Read;change(poolTop(heap s)=top)in Read.
 cbn[step evalE evalArgs evalC evalCmp evalBin bind setLoc locals heap Nat.eqb]in Run.
 change(W(Z.shiftr(U top)(U(W 40)mod 64)))with(poolTier top)in Run.
 change(W(Z.shiftl(U(poolTier top))(U(W 40)mod 64)))with(evalBin BShl(poolTier top)(W 40))in Run.
 rewrite source_index in Run.
 destruct(U(len64(heap s)(tierA 0(poolTier top)))<=?U(poolIndex top))eqn:Capacity;
  cbn[step evalE evalArgs evalBin bind setLoc locals heap Nat.eqb]in Run;[discriminate|].
 change(W(Z.shiftl(U(poolTier top))(U(W 40)mod 64)))with(evalBin BShl(poolTier top)(W 40))in Run.
 rewrite !source_index in Run.
 destruct(bound(poolIndex top)(words(heap s)(tierA 0(poolTier top))))eqn:Room;
  cbn[bind step evalE evalArgs evalBin setLoc locals heap Nat.eqb]in Run;[|discriminate].
 match type of Run with context[bound ?address ?cells]=>destruct(bound address cells)eqn:Control end;
  cbn[bind step evalE evalArgs setLoc locals heap Nat.eqb]in Run;[|discriminate].
 subst top.
 match type of Run with ?T=>idtac T end.
 change (bind (invoke p interpreter "intern_ls" [poolTop(heap s);W 1] (ready s))
  (fun result => Ok (Returned [hd(W 0)(fst result)], setLocs(snd result)[2%nat](fst result)))
  = Ok(signal,final)) in Run.
 destruct(invoke p interpreter "intern_ls"[poolTop(heap s);W 1](ready s))as[[values called]|error]eqn:Call;
  cbn[bind fst snd]in Run;[|discriminate].
 injection Run as Signal Final;subst signal final.
 exists values,called;split;[exact Call|split;[reflexivity|split;[reflexivity|]]].
 exact(AguaLStrLs1Pool.append(heap s)(locals s 0%nat)OK Room).
Qed.

Lemma lookup_original:lookup AguaCheckerSourceProgram "str_ls1"=Some AguaCheckerSourceFn1549.
Proof. vm_compute;reflexivity. Qed.

Theorem loaded fuel s value values final:
 PoolOK(heap s)->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
 "str_ls1"[value]s=Ok(values,final)->
 exists k returned called,
 fuel=Datatypes.S k /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"intern_ls"[poolTop(heap s);W 1]
  (ready(State(heap s)(localsInit[value])))=Ok(returned,called) /\
 values=[hd(W 0)returned] /\ heap final=heap called /\
 PoolOK(pushed(heap s)value) /\ PoolPrefixAgree(heap s)(pushed(heap s)value)(poolTop(heap s)) /\
 poolRead(pushed(heap s)value)(poolTop(heap s))=value /\
 poolTop(pushed(heap s)value)=add(poolTop(heap s))(W 1).
Proof.
 intros OK Run;apply invoke_body with(fd:=AguaCheckerSourceFn1549)in Run;[|exact lookup_original].
 destruct Run as(signal & last & Body & Values & Final);destruct fuel as[|k];[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)(body AguaCheckerSourceFn1549)
  (State(heap s)(localsInit[value]))=Ok(signal,last))in Body.
 destruct(body_pool AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)
  (State(heap s)(localsInit[value]))signal last OK Body)
 as(returned & called & Call & Signal & Heap & Pool & Prefix & Word & Top).
 subst signal final;cbn[retVal]in Values;subst values.
 exists k,returned,called;split;[reflexivity|split;[exact Call|split;[reflexivity|split;[exact Heap|]]]].
 split;[exact Pool|split;[exact Prefix|split;[exact Word|exact Top]]].
Qed.
End AguaLStrLs1Execution.
Print Assumptions AguaLStrLs1Execution.loaded.
