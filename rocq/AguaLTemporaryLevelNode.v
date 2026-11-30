(** Successful lv_node on a temporary level returns the exact allocated
    triple and preserves the entire caller state. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLFrontIdGet
 AguaLTemporaryLevelCode AguaLTemporaryLevelGeometry AguaLTemporaryLevelRecord.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLFrontIdGet
 AguaLTemporaryLevelCode AguaLTemporaryLevelGeometry AguaLTemporaryLevelRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTemporaryLevelNode.
Local Opaque U W add sub evalBin ld64 exec invoke.
Theorem temporary_level_node_body p k s tag left right signal final:
 TemporaryLevelRecord(heap s)(locals s 0)tag left right->
 step p k temporaryLevelNodeBody s=Ok(signal,final)->signal=Returned[tag;left;right]/\heap final=heap s.
Proof.
 intros[top[Bound[Handle[Inside[Tag[Left Right]]]]]]Body.
 unfold temporaryLevelNodeBody in Body;cbn[step evalC evalCmp evalE evalArgs bind heap locals setLoc Nat.eqb]in Body.
 change(evalBin BSub(locals s 0)(W 4294967296))with(sub(locals s 0)(W 4294967296))in Body.
 rewrite Handle,(temporary_handle_decode top Bound)in Body.
 destruct(ld64(heap s)(tier0 1)(W 192))as[header|error]eqn:ReadHeader;cbn[bind]in Body;[|discriminate].
 change(evalBin BAdd top(W 3))with(add top(W 3))in Body.
 destruct(U header<?U(add top(W 3)))eqn:Room;cbn[bind]in Body;[discriminate|].
 cbn[setLoc heap locals Nat.eqb]in Body.
 destruct(ld64(heap s)(tier0 192)top)as[tagWord|error]eqn:ReadTag;cbn[bind]in Body;[|discriminate].
 change(evalBin BAdd top(W 1))with(add top(W 1))in Body.
 destruct(ld64(heap s)(tier0 192)(add top(W 1)))as[leftWord|error]eqn:ReadLeft;cbn[bind]in Body;[|discriminate].
 change(evalBin BAdd top(W 2))with(add top(W 2))in Body.
 destruct(ld64(heap s)(tier0 192)(add top(W 2)))as[rightWord|error]eqn:ReadRight;cbn[bind]in Body;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ ReadTag)as T;rewrite Tag in T;subst tagWord.
 pose proof(front_id_ld64 _ _ _ _ ReadLeft)as L;rewrite Left in L;subst leftWord.
 pose proof(front_id_ld64 _ _ _ _ ReadRight)as R;rewrite Right in R;subst rightWord.
 injection Body as Signal Final;subst signal final;split;reflexivity.
Qed.
Local Opaque temporaryLevelNodeBody arenaLevelNodeBody.
Lemma selected_return_branch p k test branch tail s values signal final:
 evalC test s=Ok true->
 (forall result after,step p k branch s=Ok(result,after)->result=Returned values/\heap after=heap s)->
 step p k(Seq(Ite test branch Skip)tail)s=Ok(signal,final)->signal=Returned values/\heap final=heap s.
Proof.
 intros Selected Branch Run;cbn[step]in Run;rewrite Selected in Run;cbn[bind]in Run.
 destruct(step p k branch s)as[[result after]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
 destruct(Branch result after eq_refl)as[Signal Memory];subst result;cbn[bind]in Run.
 injection Run as Signal Final;subst signal final;auto.
Qed.
Theorem temporary_level_node_head p k table s tag left right signal final:
 TemporaryLevelRecord(heap s)(locals s 0)tag left right->
 step p k(levelNodeBody table)s=Ok(signal,final)->signal=Returned[tag;left;right]/\heap final=heap s.
Proof.
 intro Record;unfold levelNodeBody;apply selected_return_branch.
 - assert(High:evalBin BShr(locals s 0)(W 32)<>W 0).
   { destruct Record as[top[Bound[Handle Rest]]];rewrite Handle;apply temporary_handle_high;exact Bound. }
   cbn[evalC evalCmp evalE bind];rewrite(proj2(eqb_false _ _)High);reflexivity.
 - intros result after Run;exact(temporary_level_node_body p k s tag left right result after Record Run).
Qed.
Theorem temporary_level_node p fuel table s handle tag left right returned final:
 lookup p "lv_node"=Some(exactLevelNode table)->TemporaryLevelRecord(heap s)handle tag left right->
 invoke p(exec p fuel)"lv_node"[handle]s=Ok(returned,final)->final=s/\returned=[tag;left;right].
Proof.
 intros Lookup Record Run;destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelNode table)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body.
 change(body(exactLevelNode table))with(levelNodeBody table)in Body.
 destruct(temporary_level_node_head p(exec p fuel)table(State(heap s)(localsInit[handle]))tag left right signal last Record Body)as[Signal Memory].
 subst signal final;cbn[retVal]in Returned;cbn[heap]in Memory;rewrite Memory.
 split;[destruct s;reflexivity|exact Returned].
Qed.
End AguaLTemporaryLevelNode.
Print Assumptions AguaLTemporaryLevelNode.temporary_level_node.
